/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Asymptotic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Subsequence
import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Action
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Convergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Identity

/-!
# Limits of Floer pairs of pants with prescribed actions at the ends

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let `K` be a
perturbation which is `H_q(t) dt` far out on every end `q`, and let `J(z, x)` be almost complex
structures on a symplectic vector space `V`. In the positive end charts `φ'_r`
(`TauCeti.Floer.positiveEndChart`) the solutions of the Floer equation `(du - X_K)^{0,1} = 0` on `S`
are Floer half-cylinders for end Hamiltonians `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`), all
with `s → ∞` at the puncture.

* **Asymptotics.** If the `1`-periodic orbits of `H'_r` in a compact set `B` are nondegenerate, then
  the loops of a finite-energy solution in `B` converge along the end `r` to such an orbit,
  uniformly and in action, and the derivative is bounded far out on the end
  (`TauCeti.SymplecticForm.exists_tendstoUniformly_comp_positiveEndChart_and_norm_fderiv_le`).
* **The action window.** The action increases along every end, by at most the energy. If it tends to
  `a_r` and the energy is at most `E`, then it stays in `[a_r - E, a_r]`.
* **Compactness.** There is no bubbling in a vector space. So if the `1`-periodic orbits in `B` of
  all three end Hamiltonians are nondegenerate, a sequence of solutions in `B` with energy at most
  `E` and actions tending to `a_r` has a subsequence converging in `C¹`, locally uniformly on `S`,
  to a solution. The limit may lose energy at the ends, where Floer cylinders break off; by the
  action window its actions lie in `[a_r - E, a_r]`.

## Main definitions

* `TauCeti.SymplecticForm.floerPairsOfPants`: the Floer pairs of pants with values in a set, with
  bounded energy and with prescribed limits of the action at the ends.
* `TauCeti.SymplecticForm.floerPairsOfPantsInCharts`: the same with the ends read in given charts.

## Main results

* `TauCeti.SymplecticForm.floerPairsOfPantsInCharts_congr`: the solutions only depend on the data
  on `S`.
* `TauCeti.SymplecticForm.mem_floerPairsOfPants_congr`: membership only depends on the values on
  `S`.
* In the same namespace,
  `floerOperator_eq_zero_of_eventually_nhdsSet_eq_of_mem_floerPairsOfPants`: a Floer pair of pants
  in `B` solves the Floer equation of all data that agree with the given ones near `B`.
* `TauCeti.SymplecticForm.floerPairsOfPants_mono`: the set of Floer pairs of pants is monotone in
  the target set and the energy bound.
* `TauCeti.SymplecticForm.contDiffOn_of_mem_floerPairsOfPants`: Floer pairs of pants are as regular
  as the data.
* `TauCeti.SymplecticForm.floerPairsOfPants_pairOfPantsPerturbation_subset`: the energy bound for
  the pair-of-pants perturbation of bounded Hamiltonians.
* In the same namespace,
  `integrableOn_and_setIntegral_floerEnergyDensity_eq_of_mem_floerPairsOfPants`: the energy of a
  Floer pair of pants is the sum of the `a_r` minus the integrated curvature.
* In the same namespace,
  `exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants`: along an end `r`
  with nondegenerate orbits a Floer pair of pants converges to an orbit of action `a_r`.
* `TauCeti.SymplecticForm.hamiltonianAction_comp_positiveEndChart_mem_Icc`: the action window.
* In the same namespace,
  `isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_of_mem_floerPairsOfPants`: read in an
  end chart, a Floer pair of pants solves the Floer equation of the end datum.
* In the same namespace,
  `isFloerHalfCylinder_comp_positiveEndChart_of_mem_floerPairsOfPants`: read in an end chart, a
  Floer pair of pants is a Floer half-cylinder.
* In the same namespace,
  `exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp_of_mem_floerPairsOfPants`:
  a Floer pair of pants converges to orbits exponentially fast in `C¹` at every end.
* `TauCeti.SymplecticForm.exists_mem_floerPairsOfPants_of_tendstoLocallyUniformlyOn`: a `C¹` limit
  of Floer pairs of pants, for data that may vary along the sequence with fixed ends, is a Floer
  pair of pants, with actions in the action windows.
* `TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformlyOn_fderiv_floerPairsOfPants`:
  compactness up to breaking at the ends.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 4, on compactness, and Appendix B.4, on
  elliptic bootstrapping.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
* D. Salamon, *Lectures on Floer homology*, in: Symplectic geometry and topology, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 1, on finite-energy solutions, and Lecture 3, on
  compactness up to breaking.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold

namespace TauCeti

namespace SymplecticForm

open Floer

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- **Floer pairs of pants with prescribed actions, read in given end charts.** For charts `φ_r` of
the ends of `S = ℂ ∖ {0, 1}`, this is the set of maps `u` of class `C¹` on `S`, with values in `B`,
that solve the Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)`, with energy at most `E`, whose
loops `t ↦ u(φ_r(s, t))` have actions tending to `a_r` as `s → ∞`, for the end Hamiltonian `H'_r`
(`TauCeti.Floer.positiveEndHamiltonian`). The charts enter only through the actions at the ends. For
the positive end charts this is `TauCeti.SymplecticForm.floerPairsOfPants`. -/
def floerPairsOfPantsInCharts (ω : SymplecticForm V) (φ : Puncture → ℝ × ℝ → ℝ × ℝ)
    (K : ℂ → V → ℂ →L[ℝ] ℝ) (J : ℝ × ℝ → V → AlmostComplexStructure V) (H : Puncture → ℝ → V → ℝ)
    (B : Set V) (E : ℝ) (a : Puncture → ℝ) : Set (ℝ × ℝ → V) :=
  {u | ContDiffOn ℝ 1 u thricePuncturedSphereReal ∧ MapsTo u thricePuncturedSphereReal B ∧
    (∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
    ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E ∧
    ∀ r, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
      (fun t ↦ (u ∘ φ r) (s, t))) atTop (𝓝 (a r))}

/-- Membership in the set of Floer pairs of pants with prescribed actions, read in given end
charts. -/
theorem mem_floerPairsOfPantsInCharts {φ : Puncture → ℝ × ℝ → ℝ × ℝ} {E : ℝ} {a : Puncture → ℝ}
    {u : ℝ × ℝ → V} :
    u ∈ ω.floerPairsOfPantsInCharts φ K J H B E a ↔
      ContDiffOn ℝ 1 u thricePuncturedSphereReal ∧ MapsTo u thricePuncturedSphereReal B ∧
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
          (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E ∧
      ∀ r, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
        (fun t ↦ (u ∘ φ r) (s, t))) atTop (𝓝 (a r)) :=
  Iff.rfl

/-- The set of Floer pairs of pants with prescribed actions only depends on the perturbation and the
almost complex structures on `S = ℂ ∖ {0, 1}`, not on their values at the two punctures, and on the
almost complex structures only at the points of the target set `B`. -/
theorem floerPairsOfPantsInCharts_congr {φ : Puncture → ℝ × ℝ → ℝ × ℝ} {E : ℝ} {a : Puncture → ℝ}
    {K' : ℂ → V → ℂ →L[ℝ] ℝ} {J' : ℝ × ℝ → V → AlmostComplexStructure V}
    (hK : ∀ w, w ≠ 0 → w ≠ 1 → K w = K' w)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, EqOn (J z) (J' z) B) :
    ω.floerPairsOfPantsInCharts φ K J H B E a = ω.floerPairsOfPantsInCharts φ K' J' H B E a := by
  have hKv {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (v : ℂ) :
      (fun x ↦ K (Complex.equivRealProdCLM.symm z) x v) =
        fun x ↦ K' (Complex.equivRealProdCLM.symm z) x v := by
    rw [hK _ (mem_thricePuncturedSphereReal_iff.1 hz).1 (mem_thricePuncturedSphereReal_iff.1 hz).2]
  ext u
  rw [mem_floerPairsOfPantsInCharts, mem_floerPairsOfPantsInCharts,
    setLIntegral_congr_fun isOpen_thricePuncturedSphereReal.measurableSet fun z hz ↦
      congrArg ENNReal.ofReal (ω.floerEnergyDensity_congr_perturbation u
        (Ks' := fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1)
        (Kt' := fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I)
        (hKv hz 1) (hKv hz Complex.I))]
  refine and_congr_right' (and_congr_right fun huB ↦ and_congr_left'
    (forall₂_congr fun z hz ↦ ?_))
  rw [hJ z hz (huB hz), ω.perturbedFDeriv_congr u
    (Ks' := fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hKv hz 1) (hKv hz Complex.I)]

/-- **Floer pairs of pants with prescribed actions at the ends.** For a perturbation `K` and almost
complex structures `J(z, x)` on the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates
`ℝ × ℝ ≃ ℂ`, a set `B ⊆ V`, a bound `E` and real numbers `a_r`, this is the set of maps `u` of class
`C¹` on `S`, with values in `B`, that solve the Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)`,
with energy at most `E`, whose loops along every end `r`, read in the positive end chart `φ'_r`,
have actions tending to `a_r`, for the end Hamiltonian `H'_r`
(`TauCeti.Floer.positiveEndHamiltonian`). By
`TauCeti.SymplecticForm.exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants`
the `a_r` are the actions of the asymptotic orbits when these are nondegenerate. The values of `u`
at the two punctures are not restricted. -/
noncomputable def floerPairsOfPants (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (H : Puncture → ℝ → V → ℝ) (B : Set V) (E : ℝ)
    (a : Puncture → ℝ) : Set (ℝ × ℝ → V) :=
  ω.floerPairsOfPantsInCharts positiveEndChart K J H B E a

/-- Read in the positive end charts, the Floer pairs of pants with prescribed actions are those of
`TauCeti.SymplecticForm.floerPairsOfPants`. -/
@[simp]
theorem floerPairsOfPantsInCharts_positiveEndChart {E : ℝ} {a : Puncture → ℝ} :
    ω.floerPairsOfPantsInCharts positiveEndChart K J H B E a = ω.floerPairsOfPants K J H B E a :=
  (rfl)

/-- Membership in the set of Floer pairs of pants with prescribed actions at the ends. -/
theorem mem_floerPairsOfPants {E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → V} :
    u ∈ ω.floerPairsOfPants K J H B E a ↔
      ContDiffOn ℝ 1 u thricePuncturedSphereReal ∧ MapsTo u thricePuncturedSphereReal B ∧
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
          (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E ∧
      ∀ r, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
        (fun t ↦ (u ∘ positiveEndChart r) (s, t))) atTop (𝓝 (a r)) :=
  Iff.rfl

/-- A Floer pair of pants is of class `C¹` on `S = ℂ ∖ {0, 1}`. -/
theorem contDiffOn_one_of_mem_floerPairsOfPants {E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → V}
    (hu : u ∈ ω.floerPairsOfPants K J H B E a) : ContDiffOn ℝ 1 u thricePuncturedSphereReal :=
  (mem_floerPairsOfPants.1 hu).1

/-- A Floer pair of pants is differentiable at every point of `S = ℂ ∖ {0, 1}`. -/
theorem differentiableAt_of_mem_floerPairsOfPants {E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → V}
    (hu : u ∈ ω.floerPairsOfPants K J H B E a) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    DifferentiableAt ℝ u z :=
  ((contDiffOn_one_of_mem_floerPairsOfPants hu).contDiffAt
    (isOpen_thricePuncturedSphereReal.mem_nhds hz)).differentiableAt one_ne_zero

/-- A Floer pair of pants in `B` maps `S = ℂ ∖ {0, 1}` to `B`. -/
theorem mapsTo_of_mem_floerPairsOfPants {E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → V}
    (hu : u ∈ ω.floerPairsOfPants K J H B E a) : MapsTo u thricePuncturedSphereReal B :=
  (mem_floerPairsOfPants.1 hu).2.1

/-- A Floer pair of pants solves the Floer equation `(du - X_K)^{0,1} = 0` for the almost complex
structures `J(z, u z)` on `S = ℂ ∖ {0, 1}`. -/
theorem isComplexLinearMap_of_mem_floerPairsOfPants {E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → V}
    (hu : u ∈ ω.floerPairsOfPants K J H B E a) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V) :=
  (mem_floerPairsOfPants.1 hu).2.2.1 z hz

/-- **Floer pairs of pants in `B` solve the Floer equation of all data that agree near `B`.** Data
`(J', K'_s, K'_t)` that agree near `B` with the data `(J, K)` have the same Floer operator along
maps into `B`, so it vanishes along every Floer pair of pants in `B` for `(J, K)`. -/
theorem floerOperator_eq_zero_of_eventually_nhdsSet_eq_of_mem_floerPairsOfPants
    {J' : ℝ × ℝ → V → V →L[ℝ] V} {Ks' Kt' : ℝ × ℝ → V → ℝ}
    (hag : ∀ᶠ y in 𝓝ˢ B, ∀ z ∈ thricePuncturedSphereReal,
      J' z y = (J z y).toLinearMap.toContinuousLinearMap ∧
        Ks' z y = K (Complex.equivRealProdCLM.symm z) y 1 ∧
        Kt' z y = K (Complex.equivRealProdCLM.symm z) y Complex.I)
    {E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → V} (hu : u ∈ ω.floerPairsOfPants K J H B E a)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) : ω.floerOperator J' Ks' Kt' u z = 0 := by
  have hy := (eventually_nhdsSet_iff_forall.1 hag _ (mapsTo_of_mem_floerPairsOfPants hu hz)).mono
    fun y h ↦ h z hz
  rw [ω.floerOperator_congr_data_of_eventuallyEq u
    (J' := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (Ks' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    hy.self_of_nhds.1 (hy.mono fun y h ↦ h.2.1) (hy.mono fun y h ↦ h.2.2),
    floerOperator_eq_zero_iff]
  exact isComplexLinearMap_of_mem_floerPairsOfPants hu hz

/-- A Floer pair of pants of energy at most `E` has energy at most `E` over `S = ℂ ∖ {0, 1}`. -/
theorem setLIntegral_floerEnergyDensity_le_of_mem_floerPairsOfPants {E : ℝ} {a : Puncture → ℝ}
    {u : ℝ × ℝ → V} (hu : u ∈ ω.floerPairsOfPants K J H B E a) :
    ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E :=
  (mem_floerPairsOfPants.1 hu).2.2.2.1

/-- Along every end `r` the actions of the loops of a Floer pair of pants with prescribed actions
`a`, read in the positive end chart `φ'_r`, tend to `a_r`. -/
theorem tendsto_hamiltonianAction_of_mem_floerPairsOfPants {E : ℝ} {a : Puncture → ℝ}
    {u : ℝ × ℝ → V} (hu : u ∈ ω.floerPairsOfPants K J H B E a) (r : Puncture) :
    Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
      (fun t ↦ (u ∘ positiveEndChart r) (s, t))) atTop (𝓝 (a r)) :=
  (mem_floerPairsOfPants.1 hu).2.2.2.2 r

/-- The set of Floer pairs of pants is monotone in the target set `B` and the energy bound `E`. -/
theorem floerPairsOfPants_mono {B' : Set V} {E E' : ℝ} {a : Puncture → ℝ} (hB : B ⊆ B')
    (hE : E ≤ E') : ω.floerPairsOfPants K J H B E a ⊆ ω.floerPairsOfPants K J H B' E' a :=
  fun _ hu ↦ mem_floerPairsOfPants.2 ⟨contDiffOn_one_of_mem_floerPairsOfPants hu,
    (mapsTo_of_mem_floerPairsOfPants hu).mono_right hB,
    fun _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants hu,
    (setLIntegral_floerEnergyDensity_le_of_mem_floerPairsOfPants hu).trans
      (ENNReal.ofReal_le_ofReal hE), tendsto_hamiltonianAction_of_mem_floerPairsOfPants hu⟩

/-- A negative energy bound for Floer pairs of pants amounts to the bound zero, as the energy is
measured in `ℝ≥0∞`. -/
@[simp]
theorem floerPairsOfPants_max_zero {E : ℝ} {a : Puncture → ℝ} :
    ω.floerPairsOfPants K J H B (max E 0) a = ω.floerPairsOfPants K J H B E a := by
  ext u
  rw [mem_floerPairsOfPants, mem_floerPairsOfPants, ENNReal.ofReal_max, ENNReal.ofReal_zero,
    max_eq_left zero_le]

/-- **Floer pairs of pants are maps on `S`.** Membership in the set of Floer pairs of pants only
depends on the values on `S = ℂ ∖ {0, 1}`. -/
theorem mem_floerPairsOfPants_congr {E : ℝ} {a : Puncture → ℝ} {u v : ℝ × ℝ → V}
    (h : EqOn u v thricePuncturedSphereReal) :
    u ∈ ω.floerPairsOfPants K J H B E a ↔ v ∈ ω.floerPairsOfPants K J H B E a := by
  have hgerm (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : u =ᶠ[𝓝 z] v :=
    eventuallyEq_of_mem (isOpen_thricePuncturedSphereReal.mem_nhds hz) h
  have hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) =
        ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v z) :=
    setLIntegral_congr_fun isOpen_thricePuncturedSphereReal.measurableSet fun z hz ↦ by
      rw [ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hgerm z hz)]
  rw [mem_floerPairsOfPants, mem_floerPairsOfPants, hE]
  refine and_congr (contDiffOn_congr fun z hz ↦ h hz) (and_congr h.mapsTo_iff
    (and_congr (forall₂_congr fun z hz ↦ by
      rw [h hz, ω.perturbedFDeriv_congr_of_eventuallyEq _ _ (hgerm z hz)])
    (and_congr_right fun _ ↦ forall_congr' fun r ↦ tendsto_congr' ?_)))
  -- Far out on the ends the loops lie in `S`.
  exact (eventually_gt_atTop 0).mono fun s hs ↦
    congrArg (ω.hamiltonianAction (positiveEndHamiltonian H r)) (funext fun t ↦
      h (positiveEndChart_mem_thricePuncturedSphereReal (z := (s, t)) hs))

/-- The restriction of `u` to `S = ℂ ∖ {0, 1}` is the restriction of a Floer pair of pants exactly
when `u` is a Floer pair of pants. -/
theorem domRestrict_mem_image_domRestrict_floerPairsOfPants_iff {E : ℝ} {a : Puncture → ℝ}
    {u : ℝ × ℝ → V} :
    thricePuncturedSphereReal.domRestrict u ∈
        thricePuncturedSphereReal.domRestrict '' ω.floerPairsOfPants K J H B E a ↔
      u ∈ ω.floerPairsOfPants K J H B E a :=
  ⟨fun ⟨_, hv, hvu⟩ ↦ (mem_floerPairsOfPants_congr (domRestrict_eq_domRestrict_iff.1 hvu)).1 hv,
    fun hu ↦ ⟨u, hu, rfl⟩⟩

/-- **Floer pairs of pants are as regular as the data.** If `J(z, x)` is of class `C^ℓ` and the
perturbation of class `C^{ℓ + 1}` on `S × V`, `ℓ ≤ ∞`, then every Floer pair of pants is of class
`C^ℓ` on `S`. This is elliptic regularity,
`TauCeti.SymplecticForm.contDiffOn_of_isComplexLinearMap_perturbedFDeriv`. -/
theorem contDiffOn_of_mem_floerPairsOfPants {ℓ : ℕ∞}
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (ℓ + 1)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ ℓ
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → V} (hu : u ∈ ω.floerPairsOfPants K J H B E a) :
    ContDiffOn ℝ ℓ u thricePuncturedSphereReal :=
  ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv isOpen_thricePuncturedSphereReal
    (isOpen_thricePuncturedSphereReal.prod isOpen_univ) hJ hKs hKt (fun _ hz ↦ ⟨hz, mem_univ _⟩)
    (contDiffOn_one_of_mem_floerPairsOfPants hu) fun _ ↦
      isComplexLinearMap_of_mem_floerPairsOfPants hu

/-- **The energy bound for the pair-of-pants perturbation.** Let `K` be the pair-of-pants
perturbation (`TauCeti.Floer.pairOfPantsPerturbation`) of `C³` `1`-periodic Hamiltonians with
`|H_q| ≤ b_q`, and let the `C²` structures `J(z, x)` be tamed by `ω` for `x ∈ B`. Then every Floer
pair of pants in `B` with finite energy and actions `a_q` at the ends has energy at most
`∑ q, a_q + ∑ q, b_q`. The `a_q` are read in the positive end charts, so that `a_∞` is minus the
action of the output orbit. -/
theorem floerPairsOfPants_pairOfPantsPerturbation_subset (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {b : Puncture → ℝ}
    (hb : ∀ q t x, |H q t x| ≤ b q)
    (hJ : ContDiffOn ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x)) (E' : ℝ) :
    ω.floerPairsOfPants (pairOfPantsPerturbation H) J H B E' a ⊆
      ω.floerPairsOfPants (pairOfPantsPerturbation H) J H B (∑ q, a q + ∑ q, b q) a := by
  intro u hu
  have hK (v : ℂ) := contDiffOn_uncurry_pairOfPantsPerturbation hH hHs v
  have hus := contDiffOn_of_mem_floerPairsOfPants (ℓ := 2) (hK 1) (hK Complex.I) hJ hu
  refine mem_floerPairsOfPants.2 ⟨contDiffOn_one_of_mem_floerPairsOfPants hu,
    mapsTo_of_mem_floerPairsOfPants hu, fun _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants hu, ?_,
    tendsto_hamiltonianAction_of_mem_floerPairsOfPants hu⟩
  -- Read in the end charts, the actions of the loops of `u` along the end `q` tend to `±a_q`.
  have h := ω.lintegral_floerEnergyDensity_pairOfPantsPerturbation_le hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hb hus
    (fun z hz ↦ hJt z hz _ (mapsTo_of_mem_floerPairsOfPants hu hz))
    (fun _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants hu) (a := fun q ↦ q.endSign * a q)
    fun q ↦ ?_
  · have hS : {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1} = thricePuncturedSphereReal :=
      ext fun _ ↦ mem_thricePuncturedSphereReal_iff.symm
    simpa only [hS, ← mul_assoc, endSign_mul_self, one_mul] using h
  refine ((tendsto_hamiltonianAction_of_mem_floerPairsOfPants hu q).const_mul q.endSign).congr
    fun s ↦ ?_
  rw [hamiltonianAction_positiveEndHamiltonian (hH q)
    (fun t ↦ by simp only [comp_apply, positiveEndChart_add_one]), ← mul_assoc, endSign_mul_self,
    one_mul]
  simp only [comp_apply, positiveEndChart_mk, ← mul_assoc, endSign_mul_self, one_mul, endChart_mk]

/-- **The energy identity for Floer pairs of pants with prescribed actions.** Let the perturbation
be of class `C³` and `J(z, x)` of class `C²` on `S × V`, with `J(z, x)` tamed by `ω` for `x ∈ B`,
and let `K` be equal to `H_q(t) dt` beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians
`H_q`. The energy density of a Floer pair of pants `u` in `B` whose loops have actions tending to
`a_r` along the ends is integrable, and the energy of `u` is `∑ r, a_r - ∫ R_K(u)`. So it is
determined by the actions up to the integrated curvature, whatever the bound `E` is. -/
theorem integrableOn_and_setIntegral_floerEnergyDensity_eq_of_mem_floerPairsOfPants
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    (hKs : ContDiffOn ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → V} (hu : u ∈ ω.floerPairsOfPants K J H B E a) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal ∧
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      ∑ r, a r - ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have hu₂ : ContDiffOn ℝ 2 u thricePuncturedSphereReal := contDiffOn_of_mem_floerPairsOfPants
    (ℓ := 2) (hKs.of_le (by norm_num)) (hKt.of_le (by norm_num)) hJ hu
  have hHs (q : Puncture) : ContDiff ℝ 1 (uncurry (H q)) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q) (hKs.of_le (by norm_num))
      (hKt.of_le (by norm_num))
  have hK := contDiffAt_uncurry_perturbation (n := 1) (hKs.of_le (by norm_num))
    (hKt.of_le (by norm_num))
  have he (z) (hz : z ∈ thricePuncturedSphereReal) := ω.floerEnergyDensity_nonneg
    (hJt z hz _ (mapsTo_of_mem_floerPairsOfPants hu hz))
    (isComplexLinearMap_of_mem_floerPairsOfPants hu hz)
  have hR := ω.integrableOn_hamiltonianCurvature_of_eq_smul_endAngularForm hK hKH hH hHs
    hu₂.continuousOn
  -- In the end charts `φ_q` the actions tend to `± a_q`.
  have hA (q : Puncture) : Tendsto (fun σ ↦ ω.hamiltonianAction (H q)
      (fun t ↦ u (endChart q (q.endSign * σ, t)))) atTop (𝓝 (q.endSign * a q)) := by
    refine ((tendsto_hamiltonianAction_of_mem_floerPairsOfPants hu q).const_mul _).congr fun s ↦ ?_
    rw [comp_endChart_eq_comp_positiveEndChart, hamiltonianAction_positiveEndHamiltonian (hH q)
      fun t ↦ by simp only [comp_apply, positiveEndChart_add_one], ← mul_assoc, endSign_mul_self,
      one_mul]
    rfl
  have hS := Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal
  rw [IntegrableOn, hS] at hR ⊢
  have hE := integrable_floerEnergyDensity_of_eq_smul_endAngularForm ω hK hKH hH
    (fun q ↦ (hHs q).continuous) hu₂ he hR hA
  refine ⟨hE, ?_⟩
  rw [integral_floerEnergyDensity_eq_sum_hamiltonianAction_of_eq_smul_endAngularForm ω hK hKH hH
    (fun q ↦ (hHs q).continuous) hu₂ hE hR hA]
  simp only [endSign_mul_endSign_mul]

/-- **The actions on an end of a Floer pair of pants.** Let `K` be equal to `H_r(t) dt` beyond `T₀`
on the end `r`, for a `1`-periodic `C¹` Hamiltonian `H_r`, and suppose that beyond `T₀` the
structures `J(z, x)` read in its positive end chart `φ'_r` are `J_r(t, x)`, tamed by `ω` for
`x ∈ B`. Let `u` be a Floer pair of pants in `B` of class `C²` with energy at most `E`,
`E ≥ 0`, whose loops along the end `r` have actions tending to `a_r`. Then the action of every loop
of the end `r` beyond the height `max T₀ 0` lies in `[a_r - E, a_r]`: the action increases along the
end, by at most the energy. -/
theorem hamiltonianAction_comp_positiveEndChart_mem_Icc
    {r : Puncture} (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : Periodic (H r) 1) (hHs : ContDiff ℝ 1 (uncurry (H r)))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je ζ.2) {E : ℝ}
    (hE₀ : 0 ≤ E) {a : Puncture → ℝ} {u : ℝ × ℝ → V} (hu : u ∈ ω.floerPairsOfPants K J H B E a)
    (hu₂ : ContDiffOn ℝ 2 u thricePuncturedSphereReal) {s : ℝ}
    (hs : max T₀ 0 < s) :
    ω.hamiltonianAction (positiveEndHamiltonian H r) (fun t ↦ (u ∘ positiveEndChart r) (s, t)) ∈
      Icc (a r - E) (a r) := by
  have hHd (t : ℝ) : Differentiable ℝ (H r t) :=
    (hHs.differentiable (by norm_num)).comp (differentiable_const t |>.prodMk differentiable_id)
  obtain ⟨hv, hvper, hvB, hvfl, hvE⟩ := floer_comp_positiveEndChart_of_forall_positiveEndChart_eq
    hKH hH hHd hu₂ (by norm_num) (fun _ hz ↦ mapsTo_of_mem_floerPairsOfPants hu hz)
    (fun _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants hu) hJeq
  have h := hamiltonianAction_mem_Icc_of_tendsto_hamiltonianAction
    (contDiff_uncurry_positiveEndHamiltonian hHs) hv hvper
    (fun z hz ↦ hJet z.2 _ (hvB z.1 hz.1 z.2)) hvfl
    (hvE.trans (setLIntegral_floerEnergyDensity_le_of_mem_floerPairsOfPants hu))
    (tendsto_hamiltonianAction_of_mem_floerPairsOfPants hu r) hs
  rwa [max_eq_left hE₀] at h

/-- **The ends of a Floer pair of pants solve the end Floer equation.** Let `K` be equal to
`H_r(t) dt` beyond `T₀` on the end `r`, and suppose that beyond `T₀` the structures `J(z, x)` read
in its positive end chart `φ'_r` are `J_r(t, x)`. Then at every point `ζ` of the chart with `s ≥ T₀`
and `s > 0`, a Floer pair of pants `u` read in the chart solves the Floer equation of the end
Hamiltonian `H'_r` and the structures `J_r`. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_of_mem_floerPairsOfPants
    {r : Puncture} (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : Periodic (H r) 1) (hHd : ∀ t, Differentiable ℝ (H r t))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je ζ.2) {E : ℝ}
    {a : Puncture → ℝ} {u : ℝ × ℝ → V} (hu : u ∈ ω.floerPairsOfPants K J H B E a) {ζ : ℝ × ℝ}
    (hζT : T₀ ≤ ζ.1) (hζ : 0 < ζ.1) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Je ζ.2 ((u ∘ positiveEndChart r) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H r w.2)
        (u ∘ positiveEndChart r) ζ : ℝ × ℝ →ₗ[ℝ] V) := by
  have hz := positiveEndChart_mem_thricePuncturedSphereReal (q := r) hζ
  rw [← hJeq ζ hζT]
  exact isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart hKH hH hHd hζT
    (differentiableAt_of_mem_floerPairsOfPants hu hz)
    (isComplexLinearMap_of_mem_floerPairsOfPants hu hz)

/-- **The ends of a Floer pair of pants are Floer half-cylinders.** Let `K` be equal to `H_r(t) dt`
beyond `T₀` on the end `r`, for a `1`-periodic Hamiltonian `H_r`, let the perturbation and `J(z, x)`
be smooth on `S × V`, for `S = ℂ ∖ {0, 1}`, and suppose that beyond `T₀` the structures `J(z, x)`
read in the positive end chart `φ'_r` are `J_r(t, x)`. If the loops of a Floer pair of pants `u` in
`B` with energy at most `E` converge uniformly to `y` along the end `r`, then `u ∘ φ'_r` is a Floer
half-cylinder on `(max T₀ 0, ∞) × ℝ` for the end Hamiltonian `H'_r` and the structures `J_r`, in
`B`, with energy at most `E` and end `y`. -/
theorem isFloerHalfCylinder_comp_positiveEndChart_of_mem_floerPairsOfPants
    {r : Puncture} (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : Periodic (H r) 1) {Je : ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je ζ.2)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → V} (hu : u ∈ ω.floerPairsOfPants K J H B E a)
    {y : ℝ → V} (huy : TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) y atTop) :
    ω.IsFloerHalfCylinder (positiveEndHamiltonian H r) Je B E (max T₀ 0) y
      (u ∘ positiveEndChart r) := by
  have hHs : ContDiff ℝ 1 (uncurry (H r)) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm hKH hH (hKs.of_le (by simp))
      (hKt.of_le (by simp))
  have hHd (t : ℝ) : Differentiable ℝ (H r t) :=
    (hHs.differentiable (by simp)).comp (differentiable_const t |>.prodMk differentiable_id)
  obtain ⟨h₁, h₂, h₃, -, h₅⟩ := floer_comp_positiveEndChart_of_forall_positiveEndChart_eq hKH hH
    hHd (contDiffOn_of_mem_floerPairsOfPants (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJ hu)
    (by simp) (fun _ hz ↦ mapsTo_of_mem_floerPairsOfPants hu hz)
    (fun _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants hu) hJeq
  exact ⟨⟨h₁, h₂, h₃, fun ζ hζ ↦
    isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_of_mem_floerPairsOfPants hKH hH hHd
      hJeq hu ((le_max_left _ _).trans hζ.1.le) ((le_max_right _ _).trans_lt hζ.1),
    h₅.trans (setLIntegral_floerEnergyDensity_le_of_mem_floerPairsOfPants hu)⟩, huy⟩

end NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- **The action `a_r` is the action of an orbit.** Let `K` be equal to `H_r(t) dt` beyond `T₀` on
the end `r`, for a `1`-periodic Hamiltonian `H_r`, and let the perturbation and `J(z, x)` be smooth
on `S × V`, for `S = ℂ ∖ {0, 1}`. Suppose that beyond `T₀` the structures `J(z, x)` read in its
positive end chart `φ'_r` are `J_r(t, x)`, tamed by `ω` for `x` in a compact set `B`, that the
suspended Hamiltonian vector field of the end Hamiltonian `H'_r`
(`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, and that every `1`-periodic orbit in
`B` of `H'_r` is nondegenerate. Then along the end `r` a Floer pair of pants with actions tending to
`a_r` converges uniformly to a `1`-periodic orbit in `B` of `H'_r`, of action `a_r`, and its
derivative in the end chart is bounded far out. -/
theorem exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants
    {r : Puncture} (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : Periodic (H r) 1) (hB : IsCompact B) {Je : ℝ → V → AlmostComplexStructure V}
    (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je ζ.2) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) hL 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a) :
    (∃ y : ℝ → V, Periodic y 1 ∧
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) ∧
      (∀ t, y t ∈ B) ∧ TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) y atTop ∧
      ω.hamiltonianAction (positiveEndHamiltonian H r) y = a r) ∧
      ∃ b C, ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → ‖fderiv ℝ (v ∘ positiveEndChart r) ζ‖ ≤ C := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hvs := (contDiffOn_of_mem_floerPairsOfPants (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJ
    hv).of_le (hle (n := 3))
  -- The end Hamiltonian and the end structure are smooth, as `K` and `J` are.
  have hHs := contDiff_uncurry_of_forall_eq_smul_endAngularForm hKH hH
    (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3)))
  have hJe := (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq (n := 2)
    (hJ.of_le (hle (n := 2))) hJeq).contDiffOn (s := univ)
  obtain ⟨⟨y, hyper, hy, hyB, hyv, hyA⟩, hC⟩ :=
    exists_tendstoUniformly_comp_positiveEndChart_and_norm_fderiv_le hKH hH hHs isOpen_univ hJe hB
      (subset_univ _) hJet hJeq hL hnd hvs (mapsTo_of_mem_floerPairsOfPants hv)
      (fun _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants hv)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (setLIntegral_floerEnergyDensity_le_of_mem_floerPairsOfPants hv))
  exact ⟨⟨y, hyper, hy, hyB, hyv,
    tendsto_nhds_unique hyA (tendsto_hamiltonianAction_of_mem_floerPairsOfPants hv r)⟩, hC⟩

/-- **Exponential convergence at the ends of a Floer pair of pants.** Let `K` be equal to
`H_q(t) dt` beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q`, and let the
perturbation and `J(z, x)` be smooth on `S × V`, for `S = ℂ ∖ {0, 1}`. Suppose that beyond `T₀` the
structures `J(z, x)` read in the positive end chart `φ'_r` of every end are `J_r(t, x)`, tamed by
`ω` for `x` in the compact set `B`. Suppose that the suspended Hamiltonian vector field of every end
Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so that its
evolution is defined, and that every `1`-periodic orbit in `B` of every `H'_r` is nondegenerate.

Let `v` be a Floer pair of pants in `B` whose loops along every end `r` converge uniformly to a loop
`y_r`, which is then a `1`-periodic orbit of `H'_r` by
`TauCeti.SymplecticForm.IsFloerHalfCylinder.end_periodic` and
`TauCeti.SymplecticForm.IsFloerHalfCylinder.end_hasDerivAt`. Then `v ∘ φ'_r` and its derivative
converge to those of the stationary cylinder over `y_r` at the rate `C exp(-κ s)`, with the same `C`
and `κ > 0` for all three ends. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp_of_mem_floerPairsOfPants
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
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a)
    {y : Puncture → ℝ → V}
    (hvy : ∀ r, TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) (y r) atTop) :
    ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ r t,
      ‖(v ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (v ∘ positiveEndChart r) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t))‖ ≤
            C * Real.exp (-(κ * s)) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  refine exists_pos_eventually_forall_le_mul_exp fun r ↦ ?_
  have hHs := contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r)
    (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3)))
  have hHe := contDiff_uncurry_positiveEndHamiltonian hHs
  -- In the end chart, `v` is a Floer half-cylinder of finite energy.
  have hc := isFloerHalfCylinder_comp_positiveEndChart_of_mem_floerPairsOfPants (hKH r) (hH r)
    (hJeq r) hKs hKt hJ hv (hvy r)
  obtain ⟨x, -, -, κ, hκ, C, h⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp hHe
      (periodic_positiveEndHamiltonian (hH r)) isOpen_univ
      (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq (hJ.of_le (hle (n := 2)))
        (hJeq r)).contDiffOn (periodic_of_forall_positiveEndChart_eq r (hJeq r)) hB (subset_univ _)
      (hJet r) (hc.contDiffOn_nat 3) hc.periodic hc.mem
      (fun z hz ↦ hc.isComplexLinearMap z ⟨hz.1, mem_univ _⟩)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc.setLIntegral_floerEnergyDensity_le)
      (fun x hxper hx hxB ↦ (ω.exists_pos_forall_eq_of_isNondegenerateFixedPt (hL r) hx
        (hnd r x hxper hx hxB)).imp fun _ h ↦ ⟨h.1, fun y hy hy' hxy ↦ h.2 y hy hy' hxy⟩)
      fun x hxper hx hxB _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL r)
        (hHe.of_le (by norm_num)) hx (hnd r x hxper hx hxB)
  -- The orbit found there is the limit `y_r` of the loops.
  obtain rfl : x = y r := funext fun t ↦ by
    refine tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2 ?_) ((hvy r).tendsto_at t)
    exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (h.mono fun s hs ↦
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t))
      (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ)
  exact ⟨κ, hκ, C, h⟩

/-- **Limits of Floer pairs of pants are Floer pairs of pants.** Let `(K_c, J_c)` be data indexed by
a set of `c`, with the same ends: every `K_c` is equal to `H_q(t) dt` beyond `T₀` on each end `q`,
for `1`-periodic Hamiltonians `H_q`, and beyond `T₀` the structures `J_c(z, x)` read in the positive
end chart `φ'_r` of every end are `J_r(t, x)`, tamed by `ω` for `x` in the compact set `B`. Let
every perturbation `K_c` and every `J_c` be smooth on `S × V`, for `S = ℂ ∖ {0, 1}`. Suppose that
the suspended Hamiltonian vector field of every end Hamiltonian `H'_r`
(`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so that its evolution is defined,
and that every `1`-periodic orbit in `B` of every `H'_r` is nondegenerate.

Let `u_n` be Floer pairs of pants in `B` for the data at `c_n`, with energy at most `E`, `E ≥ 0`,
and with actions tending to `a_r` along every end `r`. If they converge in `C¹`, locally uniformly
on `S`, to a smooth solution `v` in `B` of the Floer equation for one of the data `(K_c, J_c)`, of
energy at most `E`, then the actions of `v` tend to some `b_r ∈ [a_r - E, a_r]` along every end
`r`. -/
theorem exists_mem_floerPairsOfPants_of_tendstoLocallyUniformlyOn {Q : Type*}
    {K : Q → ℂ → V → ℂ →L[ℝ] ℝ} {J : Q → ℝ × ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ c q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K c w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
    (hJeq : ∀ c r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J c (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J c p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} (hE₀ : 0 ≤ E) {a : Puncture → ℝ} {c : ℕ → Q} {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, u n ∈ ω.floerPairsOfPants (K (c n)) (J (c n)) H B E a) {c₀ : Q} {v : ℝ × ℝ → V}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v thricePuncturedSphereReal)
    (hvB : MapsTo v thricePuncturedSphereReal B)
    (hvfl : ∀ z ∈ thricePuncturedSphereReal, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J c₀ z (v z)) (ω.perturbedFDeriv (fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x Complex.I) v z : ℝ × ℝ →ₗ[ℝ] V))
    (hvE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x Complex.I) v z) ≤ ENNReal.ofReal E)
    (hconv : TendstoLocallyUniformlyOn u v atTop thricePuncturedSphereReal)
    (hdconv : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop
      thricePuncturedSphereReal) :
    ∃ b : Puncture → ℝ, (∀ r, b r ∈ Icc (a r - E) (a r)) ∧
      v ∈ ω.floerPairsOfPants (K c₀) (J c₀) H B E b := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have h1 := hle (n := 1)
  -- The end Hamiltonians are smooth, as `K` is, and the end structures are smooth, as `J` is.
  have hHs (q : Puncture) := contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH c₀ q) (hH q)
    ((hKs c₀).of_le (hle (n := 3))) ((hKt c₀).of_le (hle (n := 3)))
  have hJe (r : Puncture) :=
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq (n := 2)
      ((hJ c₀).of_le (hle (n := 2))) (hJeq c₀ r)).contDiffOn (s := univ)
  choose y _ _ _ _ hyA using fun r ↦
    (exists_tendstoUniformly_comp_positiveEndChart_and_norm_fderiv_le (hKH c₀ r) (hH r) (hHs r)
      isOpen_univ (hJe r) hB (subset_univ _) (hJet r) (hJeq c₀ r) (hL r) (hnd r)
      (hv.of_le (hle (n := 3))) hvB hvfl (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvE)).1
  refine ⟨_, fun r ↦ ?_, mem_floerPairsOfPants.2 ⟨hv.of_le h1, hvB, hvfl, hvE, hyA⟩⟩
  -- At every height the action of the loop of `v` is the limit of those of the `u_n`.
  refine isClosed_Icc.mem_of_tendsto (hyA r) ((eventually_gt_atTop (max T₀ 0)).mono fun s hs ↦ ?_)
  refine isClosed_Icc.mem_of_tendsto
    (ω.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn
      (contDiff_uncurry_positiveEndHamiltonian (hHs r)).continuous isOpen_thricePuncturedSphereReal
      (hv.of_le h1) (.of_forall fun n ↦ contDiffOn_one_of_mem_floerPairsOfPants (hu n))
      hconv hdconv (O := Ioi (max T₀ 0) ×ˢ univ) (isOpen_Ioi.prod isOpen_univ)
      (contDiff_positiveEndChart r 1).contDiffOn
      (fun z hz ↦ positiveEndChart_mem_thricePuncturedSphereReal
        ((le_max_right _ _).trans_lt hz.1)) fun t _ ↦ ⟨hs, mem_univ t⟩).2 (.of_forall fun n ↦ ?_)
  exact hamiltonianAction_comp_positiveEndChart_mem_Icc (hKH _ r) (hH r)
    ((hHs r).of_le (by norm_num)) (hJet r) (hJeq _ r) hE₀ (hu n)
    (contDiffOn_of_mem_floerPairsOfPants (ℓ := 2) ((hKs _).of_le (by simp))
      ((hKt _).of_le (by simp)) ((hJ _).of_le (hle (n := 2))) (hu n)) hs

/-- **Compactness of Floer pairs of pants, up to breaking at the ends.** Let `K` be equal to
`H_q(t) dt` beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q`, and let the
perturbation and `J(z, x)` be smooth on `S × V`, for `S = ℂ ∖ {0, 1}`, with `J(z, x)` tamed by `ω`
for `z ∈ S` and `x` in a compact set `B`. Suppose that beyond `T₀` the structures `J(z, x)` read in
the positive end chart `φ'_r` of every end are `J_r(t, x)`; these are then smooth, `1`-periodic in
`t` and tamed by `ω` on `ℝ × B`. Suppose that the suspended Hamiltonian vector field of every end
Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so that its
evolution is defined, and that every `1`-periodic orbit in `B` of every `H'_r` is nondegenerate.

Let `u_n` be Floer pairs of pants in `B` with energy at most `E`, `E ≥ 0`, and with actions tending
to `a_r` along every end `r`. Then a subsequence converges in `C¹`, locally uniformly on `S`, to a
smooth Floer pair of pants in `B` with energy at most `E`, whose actions tend to some
`b_r ∈ [a_r - E, a_r]` along every end `r`. If `b_r < a_r` then energy is lost at the end `r`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_fderiv_floerPairsOfPants
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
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
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x)) {E : ℝ} (hE₀ : 0 ≤ E)
    {a : Puncture → ℝ} {u : ℕ → ℝ × ℝ → V} (hu : ∀ n, u n ∈ ω.floerPairsOfPants K J H B E a) :
    ∃ (φ : ℕ → ℕ) (b : Puncture → ℝ), StrictMono φ ∧ (∀ r, b r ∈ Icc (a r - E) (a r)) ∧
      ∃ v ∈ ω.floerPairsOfPants K J H B E b,
        ContDiffOn ℝ (⊤ : ℕ∞) v thricePuncturedSphereReal ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop thricePuncturedSphereReal ∧
        TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop
          thricePuncturedSphereReal := by
  have huE (n : ℕ) := setLIntegral_floerEnergyDensity_le_of_mem_floerPairsOfPants (hu n)
  obtain ⟨φ, v, hφ, hv, hvB, hvfl, hvE, hconv, hdconv⟩ :=
    ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_setLIntegral_floerEnergyDensity_le
      isOpen_thricePuncturedSphereReal hB hKs hKt hJ hJt
      (fun n ↦ contDiffOn_one_of_mem_floerPairsOfPants (hu n))
      (fun n ↦ mapsTo_of_mem_floerPairsOfPants (hu n))
      (fun n _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants (hu n))
      fun C hC _ ↦ ⟨E, fun n ↦ (lintegral_mono_set hC).trans (huE n)⟩
  -- The energy is lower semicontinuous.
  replace hvE := (hvE _ subset_rfl isOpen_thricePuncturedSphereReal.measurableSet).trans
    (liminf_le_of_frequently_le' (.of_forall fun n ↦ huE (φ n)))
  obtain ⟨b, hb, hvb⟩ := exists_mem_floerPairsOfPants_of_tendstoLocallyUniformlyOn
    (K := fun _ : Unit ↦ K) (J := fun _ ↦ J) (fun _ ↦ hKH) hH hB
    (fun r ↦ forall_apply_of_forall_positiveEndChart_eq ω.Tames hJt (hJeq r)) (fun _ ↦ hJeq) hL hnd
    (fun _ ↦ hKs) (fun _ ↦ hKt) (fun _ ↦ hJ) hE₀ (c := fun _ ↦ ()) (fun n ↦ hu (φ n)) (c₀ := ())
    hv hvB hvfl hvE hconv hdconv
  exact ⟨φ, b, hφ, hb, v, hvb, hv, hconv, hdconv⟩

end SymplecticForm

end TauCeti
