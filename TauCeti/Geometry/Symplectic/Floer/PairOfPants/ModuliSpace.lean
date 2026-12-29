/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Closed
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.EnergyCount
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Velocity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.BrokenLimit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.WeaklyExact
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.WeaklyExact
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Contractible
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.WeaklyExact
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Topology.ContinuousMap.CompactConvergence.Sequential
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Moduli spaces of Floer pairs of pants in a closed weakly exact manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold. Let `H_q` be smooth Hamiltonians of period one at the three ends
`q` of `S = ℂ ∖ {0, 1}`, let `K` be a smooth perturbation on `S × M` which is `H_q(t) dt` far out on
every end `q`, and let `J(z, ·)`, `z ∈ S`, be a smooth family of almost complex structures tamed by
`ω` that does not depend on `s` far out on the ends. For instance, `K` is the pair-of-pants
perturbation built from the `H_q` (`TauCeti.Floer.pairOfPantsPerturbation`), or a perturbation of it
over a compact part of `S`, as used to achieve transversality.

A **Floer pair of pants** with asymptotic loops `x_q` is a solution `u : S → M` of the Floer
equation `(du - X_K)^{0,1} = 0` with finite energy, whose loops along every end `q` converge to
`x_q` (`TauCeti.SmoothTwoForm.IsFloerPairOfPants`). This file studies the space of these maps
(`TauCeti.SmoothTwoForm.floerPairOfPantsSpace`), with the compact-open topology of `C(S, M)`.

All ends are read in the positive end charts `φ'_q` (`TauCeti.Floer.positiveEndChart`), where the
end `q` carries the Hamiltonian `H'_q` (`TauCeti.Floer.positiveEndHamiltonian`): `H_q` on the two
inputs, and `(t, x) ↦ -H_∞(-t, x)` on the output. Except where stated, the orbits at the two inputs
are assumed contractible.

* **The ends.** The loops `x_q` are one-periodic orbits of `H'_q`, and `u` converges to them in
  `C¹`: `∂ₛ(u ∘ φ'_q) → 0` and `∂ₜ(u ∘ φ'_q) → X_{H'_q}(x_q)`. This holds in every closed manifold,
  whether or not `ω` is weakly exact or the orbits are contractible. With contractible inputs, the
  loop `x_∞` at the output is contractible too, and the actions of the loops of `u` along the end
  `q` tend to `A(x_q)`.
* **The energy.** The energy of `u` is `-∑_q A(x_q) - ∫_S R_K(u)`, where `R_K` is the curvature of
  `K`. The integrals `∫_S R_K(u)` are at least `-C` for a constant `C` which does not depend on `u`,
  so the energy is at most `-∑_q A(x_q) + C`, uniformly on the moduli space. For the pair-of-pants
  perturbation of Hamiltonians with `|H_q| ≤ B_q` one can take `C = ∑_q B_q`.
* **Convergence to broken configurations.** If the one-periodic orbits of the `H'_q` are
  nondegenerate, a sequence of Floer pairs of pants with asymptotic orbits `x_q` has a subsequence
  that converges locally uniformly on `S` to a Floer pair of pants, with asymptotic orbits `y_q`,
  and whose translates along every end `q` converge to a chain of Floer trajectories of `H'_q` from
  `y_q` to `x_q`, with strictly decreasing action. No sphere bubbles off, since `ω` is weakly exact.
* **Compactness.** If no configuration with `y ≠ x` exists, the moduli space is compact. This holds
  if the bound on the energy leaves no room for an orbit `y_q` of larger action than `x_q`.

No transversality is assumed: these statements concern the zero set of the Floer equation as a
topological space, not as a manifold.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `IsFloerPairOfPants ω K J x u`: `u` is a Floer pair of pants with asymptotic loops `x`.
* `floerPairOfPantsSpace ω K J x`: the set of these maps in `C(S, M)`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsFloerPairOfPants.congr` and `mem_floerPairOfPantsSpace_iff_of_forall_apply_eq`: only the values
  on `S` matter, so membership in the moduli space can be tested on any extension of the map.
* `IsNondegenerate.contMDiffOn_thricePuncturedSphereReal_of_floer` and
  `IsNondegenerate.setIntegral_floerEnergyDensity_nonneg_of_floer`: solutions of the Floer equation
  on `S` are smooth and have nonnegative energy, whatever their ends.
* `IsFloerPairOfPants.mem_periodicSolutions`, `IsFloerPairOfPants.tendsto_tangentBundle_mfderiv`
  and `IsFloerPairOfPants.tendsto_curveVelocity_fst`: the asymptotic loops are orbits, and the
  convergence to them holds in `C¹`, in every closed manifold.
* `IsFloerPairOfPants.exists_isCap` and `IsFloerPairOfPants.tendsto_contractibleLoopAction`: the
  ends of a Floer pair of pants with contractible inputs.
* `IsFloerPairOfPants.setIntegral_floerEnergyDensity` and
  `IsFloerPairOfPants.setIntegral_floerEnergyDensity_le`: the energy identity and the energy bound.
* `exists_isFloerPairOfPants`: solutions of finite energy are Floer pairs of pants, if the orbits
  are nondegenerate.
* `exists_subseq_tendsto_isFloerPairOfPants`: convergence to broken configurations.
* `isCompact_floerPairOfPantsSpace` and
  `isCompact_floerPairOfPantsSpace_of_forall_notMem_Ioc`: compactness of the moduli space, if
  nothing can break off, and if there is an action gap.
* `IsFloerPairOfPants.setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le` and
  `isCompact_floerPairOfPantsSpace_pairOfPantsPerturbation_of_forall_notMem_Ioc`: the energy bound
  and compactness from an action gap for the pair-of-pants perturbation, with explicit constants.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants and their compactness up to breaking at
  the ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Spectral invariants with bulk, quasi-morphisms and
  Lagrangian Floer theory*, Mem. Amer. Math. Soc. **260** (2019), on the compactification of the
  moduli spaces of pairs of pants by breaking at the three ends.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TopologicalSpace
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]

/-- **Floer pairs of pants.** Let `S = ℂ ∖ {0, 1}`, read in real coordinates. The map
`u : ℝ × ℝ → M` is a Floer pair of pants with asymptotic loops `x_q` at the three ends `q`, for the
perturbation `K` and the almost complex structures `J(z, ·)`, if on `S` it is `C¹`, solves the
Floer equation `(du - X_K)^{0,1} = 0`, and has finite energy, and if along every end the loops
`t ↦ u(φ'_q(s, t))` converge to `x_q` as `s → ∞`, locally uniformly in `t`.

Every end is read in its positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`), also the
output end `∞`. So if `K = H_q(t) dt` far out on the end `q`, as for
`TauCeti.Floer.pairOfPantsPerturbation`, the loop `x_q` belongs to the end Hamiltonian `H'_q`
(`TauCeti.Floer.positiveEndHamiltonian`): it is an orbit of `H_q` on the input ends `0` and `1`, and
an orbit of `H_∞` run backwards on the output end. The values of `u` off `S` play no role. -/
structure IsFloerPairOfPants (ω : SmoothTwoForm I M) (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (x : Puncture → ℝ → M)
    (u : ℝ × ℝ → M) : Prop where
  /-- The map is `C¹` on the pair of pants. -/
  contMDiffOn_one : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal
  /-- The map solves the Floer equation, `(du - X_K)^{0,1} = 0`, on the pair of pants. -/
  isComplexLinearMap : ∀ z ∈ thricePuncturedSphereReal,
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap
  /-- The energy density is integrable over the pair of pants. -/
  integrableOn : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u)
    thricePuncturedSphereReal
  /-- Along every end the loops converge to the loop of this end, locally uniformly in `t`. -/
  tendsto : ∀ q t, Tendsto (u ∘ positiveEndChart q) (atTop ×ˢ 𝓝 t) (𝓝 (x q t))

variable {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {x y : Puncture → ℝ → M}
  {u u' : ℝ × ℝ → M}

/-- Being a Floer pair of pants only depends on the values of the map on `S`. -/
theorem IsFloerPairOfPants.congr (hu : IsFloerPairOfPants ω K J x u)
    (h : EqOn u u' thricePuncturedSphereReal) : IsFloerPairOfPants ω K J x u' := by
  have hS := isOpen_thricePuncturedSphereReal
  refine ⟨hu.contMDiffOn_one.congr h.symm, fun z hz ↦ ?_, ?_, fun q t ↦ ?_⟩
  · exact ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _
      (h.symm.eventuallyEq_of_mem (hS.mem_nhds hz)) (hu.isComplexLinearMap z hz)
  · exact hu.integrableOn.congr_fun (fun z hz ↦ ω.floerEnergyDensity_congr_of_eventuallyEq _ _
      (h.eventuallyEq_of_mem (hS.mem_nhds hz))) hS.measurableSet
  · refine (hu.tendsto q t).congr' ?_
    filter_upwards [prod_mem_prod (Ioi_mem_atTop 0) univ_mem] with w hw
    exact h (positiveEndChart_mem_thricePuncturedSphereReal hw.1)

/-- The loops of a Floer pair of pants along an end converge pointwise to the loop of this end. -/
theorem IsFloerPairOfPants.tendsto_apply (hu : IsFloerPairOfPants ω K J x u) (q : Puncture)
    (t : ℝ) : Tendsto (fun s ↦ u (positiveEndChart q (s, t))) atTop (𝓝 (x q t)) :=
  (hu.tendsto q t).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- The **moduli space of Floer pairs of pants** with asymptotic loops `x_q`: the set of continuous
maps `S → M` which are Floer pairs of pants, with the compact-open topology of `C(S, M)`. The pair
of pants has no automorphisms preserving its ends, so nothing is divided out. -/
def floerPairOfPantsSpace (ω : SmoothTwoForm I M) (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (x : Puncture → ℝ → M) :
    Set C(thricePuncturedSphereReal, M) :=
  {f | ∃ u : ℝ × ℝ → M, IsFloerPairOfPants ω K J x u ∧ ∀ z, f z = u z}

@[simp]
theorem mem_floerPairOfPantsSpace {f : C(thricePuncturedSphereReal, M)} :
    f ∈ floerPairOfPantsSpace ω K J x ↔
      ∃ u : ℝ × ℝ → M, IsFloerPairOfPants ω K J x u ∧ ∀ z, f z = u z :=
  Iff.rfl

/-- A map `f : C(S, M)` lies in the moduli space exactly when an extension `u` of `f` to the plane,
no matter which, is a Floer pair of pants. -/
theorem mem_floerPairOfPantsSpace_iff_of_forall_apply_eq {f : C(thricePuncturedSphereReal, M)}
    (h : ∀ z, f z = u z) : f ∈ floerPairOfPantsSpace ω K J x ↔ IsFloerPairOfPants ω K J x u :=
  ⟨fun ⟨_, hv, hfv⟩ ↦ hv.congr fun z hz ↦ (hfv ⟨z, hz⟩).symm.trans (h ⟨z, hz⟩), fun hu ↦ ⟨u, hu, h⟩⟩

/-- The restriction of a Floer pair of pants to `S` is a point of the moduli space. -/
theorem IsFloerPairOfPants.restrict_mem (hu : IsFloerPairOfPants ω K J x u) :
    (⟨thricePuncturedSphereReal.domRestrict u, hu.contMDiffOn_one.continuousOn.domRestrict⟩ :
      C(thricePuncturedSphereReal, M)) ∈ floerPairOfPantsSpace ω K J x :=
  ⟨u, hu, fun _ ↦ rfl⟩

/-- The energy over `S` of a solution of the Floer equation is nonnegative, for almost complex
structures tamed by `ω`. No condition on the ends is needed. -/
theorem IsNondegenerate.setIntegral_floerEnergyDensity_nonneg_of_floer (hω : ω.IsNondegenerate)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) :
    0 ≤ ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z :=
  setIntegral_nonneg isOpen_thricePuncturedSphereReal.measurableSet fun z hz ↦
    floerEnergyDensity_nonneg hω (hJt z hz _) (hfl z hz)

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **`C¹` solutions of the Floer equation on `S` are smooth**, for smooth `K` and `J`, by elliptic
regularity. No condition on the ends is needed. -/
theorem IsNondegenerate.contMDiffOn_thricePuncturedSphereReal_of_floer (hω : ω.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal :=
  have hX (v : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := ⊤)
    (fun z hz x ↦ hK z hz x v) α
  ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv isOpen_thricePuncturedSphereReal hJ
    (hX 1) (hX Complex.I) hu hfl

/-- **Floer pairs of pants are smooth** on `S`, for smooth `K` and `J`, by elliptic regularity. -/
theorem IsFloerPairOfPants.contMDiffOn (hω : ω.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hu : IsFloerPairOfPants ω K J x u) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal :=
  hω.contMDiffOn_thricePuncturedSphereReal_of_floer hK hJ hu.contMDiffOn_one hu.isComplexLinearMap

section Closed

variable [T2Space M] [CompactSpace M] {T₀ : ℝ}
  {H : Puncture → ℝ → M → ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
  (hJ₀ : ∀ z ∈ thricePuncturedSphereReal,
    ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
  (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)

include hJ₀ hJe in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The end structures `J_q(t)` are smooth almost complex structures. -/
private theorem exists_smooth_endStructure (q : Puncture) (t : ℝ) :
    ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jq q t x v = J₀ x v := by
  obtain ⟨J₀, h⟩ := hJ₀ (positiveEndChart q (max T₀ 1, t))
    (positiveEndChart_mem_thricePuncturedSphereReal (lt_max_of_lt_right one_pos))
  exact ⟨J₀, fun x v ↦ by rw [← hJe q _ t x (le_max_left T₀ 1)]; exact h x v⟩

/-! ### The ends in a closed manifold

These results do not need `ω` to be weakly exact, nor the orbits to be contractible or
nondegenerate. -/

section Asymptotics

include hω hK hKH hH hHs hJ hJt hJe

omit [T2Space M] [CompactSpace M] in
/-- The end `q` of a Floer pair of pants, read in the positive end chart, is a smooth Floer
half-cylinder of period one in `t` with finite energy, for the end Hamiltonian `H'_q` and the end
structures `J_q(t)`. -/
private theorem IsFloerPairOfPants.halfCylinder (hu : IsFloerPairOfPants ω K J x u) (q : Puncture) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u ∘ positiveEndChart q) (Ioi 0 ×ˢ univ) ∧
      (∀ s t, (u ∘ positiveEndChart q) (s, t + 1) = (u ∘ positiveEndChart q) (s, t)) ∧
      (∀ z : ℝ × ℝ, max T₀ 2 + 1 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq q z.2 ((u ∘ positiveEndChart q) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (u ∘ positiveEndChart q) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q)) (Ici (max T₀ 2 + 1) ×ˢ Ico 0 1) := by
  obtain ⟨-, hA0, hAl⟩ := hω.floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le
    isOpen_thricePuncturedSphereReal.measurableSet (K := fun _ ↦ K) (J := fun _ ↦ J)
    (u := fun _ ↦ u) (fun _ ↦ hJt) (fun _ ↦ hu.isComplexLinearMap) (fun _ ↦ hu.integrableOn)
    fun _ ↦ le_rfl
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hω.contMDiffOn_and_floer_and_setIntegral_le_comp_positiveEndChart
    (hKH q) (hH q) ((hHs q).of_le (by simp))
    ((hω.contDiffOn_and_tames_and_periodic_of_positiveEndChart hJ hJt hJe).2.1 q) (hJe q)
    (hu.contMDiffOn hω hK hJ) hu.isComplexLinearMap hA0 (hAl 0)
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- The ends of a Floer pair of pants in a closed manifold: the asymptotic loops are orbits, the
derivatives converge to those of the stationary cylinders over them, and so `∂ₛu → 0`. -/
private theorem IsFloerPairOfPants.asymptotics_aux (hu : IsFloerPairOfPants ω K J x u)
    (q : Puncture) :
    x q ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 ∧
      (∀ (t : ℝ) (w : ℝ × ℝ), Tendsto (fun z ↦ (⟨u (positiveEndChart q z),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ positiveEndChart q) z w⟩ : TangentBundle I M))
        (atTop ×ˢ 𝓝 t)
        (𝓝 ⟨x q t, w.2 • ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)⟩)) ∧
      ∀ t : ℝ, Tendsto (fun z : ℝ × ℝ ↦ (⟨u (positiveEndChart q z),
          Manifold.curveVelocity I (fun s ↦ u (positiveEndChart q (s, z.2))) z.1⟩ :
            TangentBundle I M))
        (atTop ×ˢ 𝓝 t) (𝓝 ⟨x q t, 0⟩) := by
  obtain ⟨hJq, hJqt, hJqp⟩ := hω.contDiffOn_and_tames_and_periodic_of_positiveEndChart hJ hJt hJe
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hu.halfCylinder hω hK hKH hH hHs hJ hJt hJe q
  have hH' := contMDiff_uncurry_positiveEndHamiltonian (q := q)
    ((hHs q).of_le (m := 3) (by norm_num))
  have hHp := periodic_positiveEndHamiltonian (hH q)
  have hJ' (α : M) := (hJq q α).of_le (m := 2) (by norm_num)
  exact ⟨hω.mem_periodicSolutions_of_floer_of_tendsto_atTop hH' hHp hJ' (hJqt q) (hJqp q) h₁ h₂ h₃
      h₄ (hu.tendsto_apply q),
    hω.tendsto_tangentBundle_mfderiv_atTop_of_floer hH' hHp hJ' (hJqt q) (hJqp q) h₁ h₂ h₃ h₄
      (hu.tendsto_apply q),
    hω.tendsto_curveVelocity_fst_atTop_of_floer hH' hHp hJ' (hJqt q) (hJqp q) h₁ h₂ h₃ h₄
      (hu.tendsto_apply q)⟩

/-- The asymptotic loops of a Floer pair of pants in a closed manifold are one-periodic orbits of
the end Hamiltonians. -/
theorem IsFloerPairOfPants.mem_periodicSolutions (hu : IsFloerPairOfPants ω K J x u)
    (q : Puncture) :
    x q ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 :=
  (hu.asymptotics_aux hω hK hKH hH hHs hJ hJt hJe q).1

/-- **Floer pairs of pants converge to their orbits in `C¹`.** Along every end `q` of a Floer pair
of pants `u` in a closed manifold, read in the positive end chart, the derivatives of `u` converge
in the tangent bundle to those of the stationary cylinder over the orbit `x_q`:
`d(u ∘ φ'_q)(s, t) w → w₂ X_{H'_q(t)}(x_q(t))` for `w = (w₁, w₂)`, jointly as `s → ∞` and in `t`. By
definition only the loops of `u` converge, in `C⁰`. -/
theorem IsFloerPairOfPants.tendsto_tangentBundle_mfderiv (hu : IsFloerPairOfPants ω K J x u)
    (q : Puncture) (t : ℝ) (w : ℝ × ℝ) :
    Tendsto (fun z ↦ (⟨u (positiveEndChart q z),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ positiveEndChart q) z w⟩ : TangentBundle I M)) (atTop ×ˢ 𝓝 t)
      (𝓝 ⟨x q t, w.2 • ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)⟩) :=
  (hu.asymptotics_aux hω hK hKH hH hHs hJ hJt hJe q).2.1 t w

/-- **`∂ₛu → 0` along the ends of a Floer pair of pants.** The velocities of the curves
`s ↦ u(φ'_q(s, t))` along every end `q` converge in the tangent bundle to zero over the orbit `x_q`,
jointly as `s → ∞` and in `t`. This is the condition on the ends in the Fredholm theory of the
linearized Floer operator along `u`; the limit of `∂ₜu` follows from it and the Floer equation
(`TauCeti.SmoothTwoForm.tendsto_curveVelocity_snd_of_floer`). -/
theorem IsFloerPairOfPants.tendsto_curveVelocity_fst (hu : IsFloerPairOfPants ω K J x u)
    (q : Puncture) (t : ℝ) :
    Tendsto (fun z : ℝ × ℝ ↦ (⟨u (positiveEndChart q z),
        Manifold.curveVelocity I (fun s ↦ u (positiveEndChart q (s, z.2))) z.1⟩ :
          TangentBundle I M))
      (atTop ×ˢ 𝓝 t) (𝓝 ⟨x q t, 0⟩) :=
  (hu.asymptotics_aux hω hK hKH hH hHs hJ hJt hJe q).2.2 t

end Asymptotics

include hω hωe hK hKH hH hHs hJ hJt hJ₀ hJe

/-- **The translated ends of Floer pairs of pants converge.** Let `u k` be smooth solutions of the
Floer equation on `S`, of energy at most `A`, whose ends `q` have capped loops, and let `R k → ∞`.
Along a subsequence the translates by `R k` of the ends `q` converge locally uniformly to a smooth
Floer cylinder `v` of `H'_q` with finite energy and capped loops, and the actions of their loops
converge to those of `v`. -/
private theorem exists_subseq_tendsto_end {u : ℕ → ℝ × ℝ → M} {x : ℕ → Puncture → ℝ → M}
    (hu : ∀ k, IsFloerPairOfPants ω K J (x k) (u k)) {A : ℝ}
    (hA : ∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ A)
    (q : Puncture) (hcap : ∀ k, ∃ w, IsCap I w fun t ↦ u k (positiveEndChart q (1, t)))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v ∧
      (∀ s t, v (s, t + 1) = v (s, t)) ∧
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q z.2 (v z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v
          z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v)
        (univ ×ˢ Ico 0 1) ∧
      (∀ z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) (positiveEndChart q (p.2 + (R (φ p.1), 0))))
        (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
      ∀ r, (∃ w, IsCap I w fun t ↦ v (r, t)) ∧
        Tendsto (fun n ↦ contractibleLoopAction ω.val (positiveEndHamiltonian H q)
          fun t ↦ u (φ n) (positiveEndChart q (R (φ n) + r, t))) atTop
          (𝓝 (contractibleLoopAction ω.val (positiveEndHamiltonian H q) fun t ↦ v (r, t))) := by
  obtain ⟨N, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e := he.of_le (by simp)
  obtain ⟨hJq, hJqt, hJqp⟩ := hω.contDiffOn_and_tames_and_periodic_of_positiveEndChart hJ hJt hJe
  have hJq₀ := exists_smooth_endStructure hJ₀ hJe
  have hsm (k : ℕ) := (hu k).contMDiffOn hω hK hJ
  obtain ⟨-, hA0, hAl⟩ := hω.floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le
    isOpen_thricePuncturedSphereReal.measurableSet (K := fun _ ↦ K)
    (J := fun _ ↦ J) (fun _ ↦ hJt) (fun k ↦ (hu k).isComplexLinearMap)
    (fun k ↦ (hu k).integrableOn) hA
  obtain ⟨φ, v, hφ, hv, hvper, hconv, -, hd, hvfl, hvint, -⟩ :=
    hω.exists_tendstoLocallyUniformly_comp_positiveEndChart_subseq_of_isWeaklyExact hωe (hH q)
      ((hHs q).of_le (by norm_num)) (fun α ↦ (hJq q α).of_le (by norm_num)) (hJqt q) (hJqp q)
      (hJq₀ q) he₁ hemb.injective (T₀ := max T₀ 2) (K := fun _ ↦ K)
      (fun _ w x hw ↦ hKH q w x ((le_max_left _ _).trans hw))
      (fun _ s t x hs ↦ hJe q s t x ((le_max_left _ _).trans hs)) hR hsm
      (fun k ↦ (hu k).isComplexLinearMap) hA0 hAl
  refine ⟨φ, v, hφ, hv, hvper, hvfl, hvint, fun z ↦ ?_, fun r ↦ ?_⟩
  · exact hemb.isInducing.tendsto_prod_nhds_of_tendstoLocallyUniformly hconv
      hv.continuous.continuousAt
  · exact exists_isCap_and_tendsto_contractibleLoopAction_add_of_contMDiffOn hωe
      (contMDiff_uncurry_positiveEndHamiltonian (hHs q)).continuous hemb.continuous hemb.injective
      (u := fun n ↦ u (φ n) ∘ positiveEndChart q) (a := 0)
      (fun n ↦ ((hsm (φ n)).of_le (by simp)).comp
        (contDiff_positiveEndChart q _).contMDiff.contMDiffOn
        fun _ hz ↦ positiveEndChart_mem_thricePuncturedSphereReal hz.1)
      (fun n s t ↦ by simp only [comp_apply, positiveEndChart_add_one])
      (fun n ↦ ⟨1, one_pos, hcap (φ n)⟩) (hR.comp hφ.tendsto_atTop) hv hvper hconv hd r

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] hωe hK hKH hH hHs hJ hJ₀
  hJe in
/-- The energy of a Floer pair of pants is nonnegative. -/
theorem IsFloerPairOfPants.setIntegral_floerEnergyDensity_nonneg
    (hu : IsFloerPairOfPants ω K J x u) :
    0 ≤ ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z :=
  hω.setIntegral_floerEnergyDensity_nonneg_of_floer hJt hu.isComplexLinearMap

section Ends

variable (hx : ∀ q, q ≠ .inf → ∃ w, IsCap I w (x q))

include hx

omit [CompactSpace M] hωe hKH hH hHs hJt hJ₀ hJe in
/-- **The loops along all three ends are contractible**: if the asymptotic loops of a Floer pair of
pants at the two input ends have caps, then so has its loop at every height `s ≥ 0` of every end,
the output included. -/
theorem IsFloerPairOfPants.exists_isCap_apply (hu : IsFloerPairOfPants ω K J x u) (q : Puncture)
    {s : ℝ} (hs : 0 ≤ s) : ∃ w, IsCap I w fun t ↦ u (positiveEndChart q (s, t)) :=
  exists_isCap_comp_positiveEndChart (hu.contMDiffOn hω hK hJ)
    (fun r hr ↦ ⟨0, le_rfl, exists_isCap_comp_positiveEndChart_of_tendsto
      (hu.contMDiffOn hω hK hJ) hr (hx r hr) (hu.tendsto r)⟩) q hs

/-- The ends of a Floer pair of pants: the asymptotic loops are contractible, and the actions of the
end loops tend to theirs. -/
private theorem IsFloerPairOfPants.ends_aux (hu : IsFloerPairOfPants ω K J x u) (q : Puncture) :
    (∃ w, IsCap I w (x q)) ∧
      Tendsto (fun s ↦ contractibleLoopAction ω.val (positiveEndHamiltonian H q)
        fun t ↦ u (positiveEndChart q (s, t))) atTop
          (𝓝 (contractibleLoopAction ω.val (positiveEndHamiltonian H q) (x q))) := by
  -- Along any heights `R k → ∞` the translated ends converge to the cylinder over `x q`.
  have key {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
      (∃ w, IsCap I w (x q)) ∧ ∃ φ : ℕ → ℕ,
        Tendsto (fun n ↦ contractibleLoopAction ω.val (positiveEndHamiltonian H q)
          fun t ↦ u (positiveEndChart q (R (φ n), t))) atTop
            (𝓝 (contractibleLoopAction ω.val (positiveEndHamiltonian H q) (x q))) := by
    obtain ⟨φ, v, hφ, -, -, -, -, hpt, hact⟩ := exists_subseq_tendsto_end hω hωe hK hKH
      hH hHs hJ hJt hJ₀ hJe (u := fun _ ↦ u) (fun _ ↦ hu) (fun _ ↦ le_rfl) q
      (fun _ ↦ hu.exists_isCap_apply hω hK hJ hx q zero_le_one) hR
    have hvx (s t : ℝ) : v (s, t) = x q t := by
      refine tendsto_nhds_unique ((hpt (s, t)).comp (tendsto_id.prodMk tendsto_const_nhds)) ?_
      simpa [Function.comp_def] using (hu.tendsto_apply q t).comp
        (tendsto_atTop_add_const_left _ s (hR.comp hφ.tendsto_atTop))
    have hv₀ : (fun t ↦ v (0, t)) = x q := funext (hvx 0)
    refine ⟨hv₀ ▸ (hact 0).1, φ, ?_⟩
    simpa [hv₀] using (hact 0).2
  exact ⟨(key tendsto_natCast_atTop_atTop).1, tendsto_of_subseq_tendsto fun _ hR ↦ (key hR).2⟩

/-- If the asymptotic orbits of a Floer pair of pants at the two inputs are contractible, then so is
its asymptotic orbit at the output. -/
theorem IsFloerPairOfPants.exists_isCap (hu : IsFloerPairOfPants ω K J x u) (q : Puncture) :
    ∃ w, IsCap I w (x q) :=
  (hu.ends_aux hω hωe hK hKH hH hHs hJ hJt hJ₀ hJe hx q).1

/-- The actions of the loops of a Floer pair of pants along an end tend to the action of its
asymptotic orbit there. -/
theorem IsFloerPairOfPants.tendsto_contractibleLoopAction (hu : IsFloerPairOfPants ω K J x u)
    (q : Puncture) :
    Tendsto (fun s ↦ contractibleLoopAction ω.val (positiveEndHamiltonian H q)
      fun t ↦ u (positiveEndChart q (s, t))) atTop
        (𝓝 (contractibleLoopAction ω.val (positiveEndHamiltonian H q) (x q))) :=
  (hu.ends_aux hω hωe hK hKH hH hHs hJ hJt hJ₀ hJe hx q).2

/-- **The energy of a Floer pair of pants** is minus the sum of the actions of its asymptotic
orbits, read in the positive end charts, minus the integrated curvature of the perturbation. -/
theorem IsFloerPairOfPants.setIntegral_floerEnergyDensity (hu : IsFloerPairOfPants ω K J x u) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z =
      -(∑ q, contractibleLoopAction ω.val (positiveEndHamiltonian H q) (x q)) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z) :=
  hω.integral_floerEnergyDensity_eq_neg_sum_sub_of_tendsto_contractibleLoopAction hωe
    (fun z hz x v ↦ (hK z hz x v).of_le (by simp)) hKH hH
    (fun q ↦ (hHs q).of_le (by simp)) (hu.contMDiffOn hω hK hJ)
    (fun q _ ↦ ⟨0, le_rfl, hu.exists_isCap_apply hω hK hJ hx q le_rfl⟩) hu.integrableOn
    (hu.tendsto_contractibleLoopAction hω hωe hK hKH hH hHs hJ hJt hJ₀ hJe hx)

/-- **The energy bound for Floer pairs of pants.** If the integrated curvature of `K` along a Floer
pair of pants is at least `-C`, then its energy is at most `C` minus the sum of the actions of its
asymptotic orbits. Since `C` can be chosen uniformly in the map
(`exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm`), the energy is bounded
uniformly on each moduli space. -/
theorem IsFloerPairOfPants.setIntegral_floerEnergyDensity_le (hu : IsFloerPairOfPants ω K J x u)
    {C : ℝ} (hC : -C ≤ ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z)) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z ≤
      -(∑ q, contractibleLoopAction ω.val (positiveEndHamiltonian H q) (x q)) + C := by
  rw [hu.setIntegral_floerEnergyDensity hω hωe hK hKH hH hHs hJ hJt hJ₀ hJe hx]
  linarith

/-- If a Floer pair of pants with asymptotic orbits `x_q` exists along which the integrated
curvature of `K` is at least `-C`, then the actions of the `x_q`, read in the positive end charts,
add up to at most `C`. -/
theorem IsFloerPairOfPants.sum_contractibleLoopAction_le (hu : IsFloerPairOfPants ω K J x u)
    {C : ℝ} (hC : -C ≤ ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z)) :
    ∑ q, contractibleLoopAction ω.val (positiveEndHamiltonian H q) (x q) ≤ C := by
  linarith [hu.setIntegral_floerEnergyDensity_nonneg hω hJt,
    hu.setIntegral_floerEnergyDensity_le hω hωe hK hKH hH hHs hJ hJt hJ₀ hJe hx hC]

end Ends

/-- **A level of a broken limit is a Floer trajectory.** Let the translates by `R k → ∞` of the ends
`q` of Floer pairs of pants of bounded energy converge pointwise, off the lines `{s} × ℝ` for
finitely many `s`, to a map `w₀` whose loops converge to `a` as `s → -∞` and to `b` as `s → ∞`. Then
`w₀` agrees off these lines with a Floer trajectory `w` from `a` to `b`, and the translates converge
to `w` everywhere, locally uniformly. -/
private theorem exists_isFloerTrajectory_of_tendsto {u : ℕ → ℝ × ℝ → M}
    {x : ℕ → Puncture → ℝ → M} (hu : ∀ k, IsFloerPairOfPants ω K J (x k) (u k)) {A : ℝ}
    (hA : ∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ A)
    (q : Puncture) (hcap : ∀ k, ∃ w, IsCap I w fun t ↦ u k (positiveEndChart q (1, t)))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {w₀ : ℝ × ℝ → M} {B : Finset ℝ}
    (hw₀ : ∀ s ∉ B, ∀ t, Tendsto (fun k ↦ u k (positiveEndChart q ((s, t) + (R k, 0)))) atTop
      (𝓝 (w₀ (s, t)))) {N : ℕ} {e : M → EuclideanSpace ℝ (Fin N)} (he : IsEmbedding e)
    {a b : ℝ → M} (ha : Continuous a) (hb : Continuous b)
    (hbot : TendstoUniformly (fun s t ↦ e (w₀ (s, t))) (e ∘ a) atBot)
    (htop : TendstoUniformly (fun s t ↦ e (w₀ (s, t))) (e ∘ b) atTop) :
    ∃ w : C(ℝ × ℝ, M), IsFloerTrajectory ω (positiveEndHamiltonian H q) (Jq q) a b w ∧
      (∀ z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u p.1 (positiveEndChart q (p.2 + (R p.1, 0))))
        (atTop ×ˢ 𝓝 z) (𝓝 (w z))) ∧
      ∀ r, Tendsto (fun k ↦ contractibleLoopAction ω.val (positiveEndHamiltonian H q)
        fun t ↦ u k (positiveEndChart q (R k + r, t))) atTop
        (𝓝 (contractibleLoopAction ω.val (positiveEndHamiltonian H q) fun t ↦ w (r, t))) := by
  -- Along every sequence of indices a further subsequence converges everywhere, to a limit that
  -- agrees with `w₀` off the lines.
  have key {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :=
    exists_subseq_tendsto_end hω hωe hK hKH hH hHs hJ hJt hJ₀ hJe (u := fun k ↦ u (n k))
      (fun k ↦ hu (n k)) (fun k ↦ hA (n k)) q (fun k ↦ hcap (n k)) (hR.comp hn)
  have heq {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {v : ℝ × ℝ → M}
      (hv : ∀ z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦
        u (n p.1) (positiveEndChart q (p.2 + (R (n p.1), 0)))) (atTop ×ˢ 𝓝 z) (𝓝 (v z)))
      {s : ℝ} (hs : s ∉ B) (t : ℝ) : v (s, t) = w₀ (s, t) :=
    tendsto_nhds_unique ((hv (s, t)).comp (tendsto_id.prodMk tendsto_const_nhds))
      ((hw₀ s hs t).comp hn)
  obtain ⟨φ, v, hφ, hv, hvper, hvfl, hvint, hpt, hact⟩ := key tendsto_id
  have hvw {s : ℝ} (hs : s ∉ B) (t : ℝ) := heq hφ.tendsto_atTop hpt hs t
  have hend {l : Filter ℝ} (hl : ∀ᶠ s in l, s ∉ B) {c : ℝ → M} (hc : Continuous c)
      (h : TendstoUniformly (fun s t ↦ e (w₀ (s, t))) (e ∘ c) l) (t : ℝ) :
      Tendsto v (l ×ˢ 𝓝 t) (𝓝 (c t)) :=
    he.isInducing.tendsto_prod_nhds_of_tendstoLocallyUniformly
      (h.tendstoLocallyUniformly.congr_inseparable <|
        hl.mono fun s hs t ↦ .of_eq (congrArg e (hvw hs t).symm))
      hc.continuousAt
  -- Hence all these limits are `v`, and the whole sequence converges.
  have key' {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∀ z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (n (ψ p.1)) (positiveEndChart q
        (p.2 + (R (n (ψ p.1)), 0)))) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
      ∀ r, Tendsto (fun k ↦ contractibleLoopAction ω.val (positiveEndHamiltonian H q)
        fun t ↦ u (n (ψ k)) (positiveEndChart q (R (n (ψ k)) + r, t))) atTop
        (𝓝 (contractibleLoopAction ω.val (positiveEndHamiltonian H q) fun t ↦ v (r, t))) := by
    obtain ⟨ψ, v', hψ, hv', -, -, -, hpt', hact'⟩ := key hn
    obtain rfl : v' = v := hv'.continuous.ext_on
      ((B.countable_toSet.dense_compl ℝ).prod dense_univ) hv.continuous fun z hz ↦
        (heq (hn.comp hψ.tendsto_atTop) hpt' hz.1 z.2).trans (hvw hz.1 z.2).symm
    exact ⟨ψ, hψ, hpt', fun r ↦ (hact' r).2⟩
  refine ⟨⟨v, hv.continuous⟩, ⟨hv.of_le one_le_two, hvper, hvfl, hvint, ⟨0, (hact 0).1⟩,
    hend (atBot_le_cofinite B.finite_toSet.compl_mem_cofinite) ha hbot,
    hend (atTop_le_cofinite B.finite_toSet.compl_mem_cofinite) hb htop⟩,
    fun z ↦ tendsto_of_subseq_tendsto fun ns hns ↦ ?_,
    fun r ↦ tendsto_of_subseq_tendsto fun n hn ↦ ?_⟩
  · obtain ⟨ψ, hψ, h, -⟩ := key' (tendsto_fst.comp hns)
    exact ⟨ψ, (h z).comp (tendsto_id.prodMk ((tendsto_snd.comp hns).comp hψ.tendsto_atTop))⟩
  · obtain ⟨ψ, -, -, h⟩ := key' hn
    exact ⟨ψ, h r⟩

/-- **Convergence on the pair of pants.** Floer pairs of pants of energy at most `A` converge along
a subsequence, locally uniformly on the whole of `S`, to a smooth solution of finite energy. -/
private theorem exists_subseq_tendsto_core {u : ℕ → ℝ × ℝ → M} {x : ℕ → Puncture → ℝ → M}
    (hu : ∀ k, IsFloerPairOfPants ω K J (x k) (u k)) {A : ℝ}
    (hA : ∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ A) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v thricePuncturedSphereReal ∧
      (∀ z ∈ thricePuncturedSphereReal, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (v z)) (ω.perturbedMFDeriv
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
          v z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v)
        thricePuncturedSphereReal ∧
      ∀ z ∈ thricePuncturedSphereReal, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) p.2)
        (atTop ×ˢ 𝓝 z) (𝓝 (v z)) := by
  obtain ⟨N, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e := he.of_le (by simp)
  have hX₀ (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2)
    (U := thricePuncturedSphereReal) (K := fun z x ↦ K (equivRealProdCLM.symm z) x w)
    (fun z hz x ↦ (hK z hz x w).of_le (by norm_num)) α
  -- The data as a constant family over the parameter window `{0} ⊆ ℝ`.
  have hproj {D : Set (ℝ × ℝ × ℝ)} (hD : IsCompact D)
      (hDS : D ⊆ univ ×ˢ thricePuncturedSphereReal) :=
    have hDS' : Prod.snd '' D ⊆ thricePuncturedSphereReal :=
      image_subset_iff.2 fun _ hz ↦ (hDS hz).2
    hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le (hD.image continuous_snd)
      isCompact_univ (fun α _ ↦ (hJ α).continuousOn.mono (prod_mono hDS' subset_rfl))
      (fun α _ ↦ (hX₀ 1 α).continuousOn.mono (prod_mono hDS' subset_rfl))
      (fun α _ ↦ (hX₀ Complex.I α).continuousOn.mono (prod_mono hDS' subset_rfl))
      (fun z hz x _ ↦ hJt z (hDS' hz) x) he₁
  have hX (w : ℂ) (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (R := ℝ)
    (T := (univ ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target) (hX₀ w α)
    fun _ hq ↦ ⟨hq.1.2, hq.2⟩
  obtain ⟨φ, hφ, -, -, -, v, -, hv, hconv, -, -, hvfl, hvint, -⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_comp_subseq_of_cylindrical_of_isWeaklyExact hωe
      (K := fun _ : ℝ ↦ K) (J := fun _ : ℝ ↦ J)
      (W := univ ×ˢ thricePuncturedSphereReal) (C := {0}) (T₀ := max T₀ 2)
      (Jq := fun q t ↦ Jq q (q.endSign * t))
      (isOpen_univ.prod isOpen_thricePuncturedSphereReal) isCompact_singleton
      (prod_mono (subset_univ _) subset_rfl)
      (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const ((hJ α).of_le (by norm_num))
        fun _ hq ↦ ⟨hq.1.2, hq.2⟩) (hX 1) (hX Complex.I) (fun _ hz ↦ hJt _ hz.2) (fun _ _ ↦ hJ₀)
      (fun D hD hDS ↦ by
        obtain ⟨c, hc, -, h, -⟩ := hproj hD hDS
        exact ⟨c, hc, fun z hz x ↦ h _ (mem_image_of_mem _ hz) x (mem_univ x)⟩)
      (fun D hD hDS ↦ by
        obtain ⟨-, -, B, -, h⟩ := hproj hD hDS
        exact ⟨B, fun z hz x ↦ h _ (mem_image_of_mem _ hz) x (mem_univ x)⟩)
      (fun _ _ q w x hw ↦ hKH q w x ((le_max_left _ _).trans hw)) hH
      (fun q ↦ (hHs q).of_le (by norm_num))
      (fun _ _ q s t x hs ↦ by
        rw [endChart_eq_positiveEndChart, hJe q s _ x ((le_max_left _ _).trans hs)])
      he₁ hemb.injective (p := fun _ ↦ 0) (fun _ ↦ rfl) (fun k ↦ (hu k).contMDiffOn hω hK hJ)
      (fun k ↦ (hu k).isComplexLinearMap) (fun k ↦ (hu k).integrableOn) hA
  exact ⟨φ, v, hφ, hv, hvfl, hvint, fun z hz ↦ hemb.isEmbedding.tendsto_nhds_iff.2 <|
    (isOpen_thricePuncturedSphereReal.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      (hemb.continuous.comp_continuousOn hv.continuousOn)).1 hconv z hz⟩

omit [T2Space M] [CompactSpace M] hJ₀ in
/-- **Levels at which energy concentrates are not constant.** If the ends `q` of Floer pairs of
pants carry energy at least `δ > 0` between the heights `R k` and `R k + ℓ`, and the actions of the
loops at these heights converge to those of the loops of `w` at the heights `0` and `ℓ`, then `w`
depends on `s`. -/
private theorem exists_apply_ne_of_le_lintegral {u : ℕ → ℝ × ℝ → M} {x : ℕ → Puncture → ℝ → M}
    (hu : ∀ k, IsFloerPairOfPants ω K J (x k) (u k)) (q : Puncture)
    (hcap : ∀ k, ∃ w, IsCap I w fun t ↦ u k (positiveEndChart q (1, t))) {δ ℓ : ℝ} (hδ : 0 < δ)
    (hℓ : 0 < ℓ) {R : ℕ → ℝ} (hR : ∀ k, max T₀ 2 < R k)
    (hE : ∀ k, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (R k) (R k + ℓ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u k ∘ positiveEndChart q) z)) {w : ℝ × ℝ → M}
    (hw : ∀ r, Tendsto (fun k ↦ contractibleLoopAction ω.val (positiveEndHamiltonian H q)
      fun t ↦ u k (positiveEndChart q (R k + r, t))) atTop
      (𝓝 (contractibleLoopAction ω.val (positiveEndHamiltonian H q) fun t ↦ w (r, t)))) :
    ∃ s t, w (s, t) ≠ w (0, t) := by
  by_contra! hne
  have hJqt := (hω.contDiffOn_and_tames_and_periodic_of_positiveEndChart hJ hJt hJe).2.1 q
  -- The energy between the two heights is the drop of the action, which is therefore at least `δ`.
  have hle (k : ℕ) : δ ≤ contractibleLoopAction ω.val (positiveEndHamiltonian H q)
        (fun t ↦ u k (positiveEndChart q (R k + 0, t))) -
      contractibleLoopAction ω.val (positiveEndHamiltonian H q)
        fun t ↦ u k (positiveEndChart q (R k + ℓ, t)) := by
    obtain ⟨h₁, h₂, h₃⟩ := contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart
      (T₀ := max T₀ 2) (fun w x hw ↦ hKH q w x ((le_max_left _ _).trans hw)) (hH q)
      ((hHs q).of_le (by simp)) (fun s t x hs ↦ hJe q s t x ((le_max_left _ _).trans hs))
      (n := 2) (by norm_num)
      (((hu k).contMDiffOn hω hK hJ).of_le (by simp)) (hu k).isComplexLinearMap
    have h := (hE k).trans (lintegral_mono_set (prod_mono_left Ioo_subset_Icc_self))
    rw [hω.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub_of_contMDiffOn
      hωe ((contMDiff_uncurry_positiveEndHamiltonian (hHs q)).of_le (by simp)) hJqt h₁ h₂
      ⟨1, one_pos, hcap k⟩ ((lt_max_of_lt_right two_pos).trans (hR k))
      (le_add_of_nonneg_right hℓ.le) fun z hz ↦ h₃ z (by simpa using (hR k).le.trans hz.1.1)] at h
    simpa [hδ.not_ge] using (ENNReal.ofReal_le_ofReal_iff' .. |>.1 h)
  have := ge_of_tendsto' ((hw 0).sub (hw ℓ)) hle
  simp only [hne ℓ, sub_self] at this
  exact this.not_gt hδ

section Nondegenerate

variable (hnd : ∀ q, ∀ x ∈ periodicSolutions
    (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
  IsNondegenerateFixedPt I (timeDependentFlowOf
    (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))

include hnd

omit hωe hJ₀ in
/-- **Finite energy solutions are Floer pairs of pants.** If the one-periodic orbits of the end
Hamiltonians `H'_q` are nondegenerate, a `C¹` solution of the Floer equation on `S` with finite
energy converges along every end `q` to a one-periodic orbit of `H'_q`. -/
theorem exists_isFloerPairOfPants
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hfl : ∀ z ∈ thricePuncturedSphereReal, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (u z)) (ω.perturbedMFDeriv
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal) :
    ∃ y : Puncture → ℝ → M, (∀ q, y q ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
      IsFloerPairOfPants ω K J y u := by
  obtain ⟨N, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e := he.of_le (by simp)
  obtain ⟨hJq, hJqt, hJqp⟩ := hω.contDiffOn_and_tames_and_periodic_of_positiveEndChart hJ hJt hJe
  have hsm := hω.contMDiffOn_thricePuncturedSphereReal_of_floer hK hJ hu hfl
  have hKH (q : Puncture) (w : ℂ) (x : M) (hw : max T₀ 2 ≤ q.endSign * (q.endCoord w).re) :=
    hKH q w x ((le_max_left _ _).trans hw)
  have hend (q : Puncture) : ∃ y ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      ∀ t, Tendsto (u ∘ positiveEndChart q) (atTop ×ˢ 𝓝 t) (𝓝 (y t)) := by
    have hH' := contMDiff_uncurry_positiveEndHamiltonian (q := q) (hHs q)
    have hHp := periodic_positiveEndHamiltonian (hH q)
    obtain ⟨hJ', hX', ⟨c, hc, hJc⟩, -⟩ :=
      hω.contDiffOn_and_exists_pos_and_eventually_eq_of_isNondegenerateFixedPt
        (hH'.of_le (by norm_num)) (fun α ↦ (hJq q α).of_le (by norm_num)) (hJqt q) (hJqp q)
        he₁ hemb.injective (hnd q)
    obtain ⟨h₁, h₂, h₃⟩ := contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart
      (hKH q) (hH q) ((hHs q).of_le (by simp))
      (fun s t x hs ↦ hJe q s t x ((le_max_left _ _).trans hs))
      (n := 3) (by norm_num) (hsm.of_le (by simp)) hfl
    have hE := setLIntegral_floerEnergyDensity_comp_positiveEndChart_le (ω := ω) q (hKH q)
      (hH q)
      (fun t ↦ ((hHs q).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp))
      (hsm.mdifferentiableOn (by simp)) (le_max_of_le_right zero_le_two) (le_refl (max T₀ 2))
    obtain ⟨y, hy, hyu, -⟩ :=
      hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_cylindrical
        (hH'.of_le (by norm_num)) hHp hJ' hX' he₁ hemb.injective
        (fun p ↦ injective_mvfderiv_iff.2 (hde p)) hc hJc (hnd q)
        (h₁.mono (prod_mono_left (Ioi_subset_Ioi (le_max_of_le_right zero_le_two))))
        (fun s _ ↦ h₂ s) (fun z hz ↦ h₃ z (by simpa using hz.1.le))
        (hE.trans_lt hint.setLIntegral_lt_top).ne
    exact ⟨y, hy, fun t ↦ hemb.isInducing.tendsto_prod_nhds_of_tendstoLocallyUniformly
      hyu.tendstoLocallyUniformly (continuous_of_mem_periodicSolutions hy).continuousAt⟩
  choose y hy hyu using hend
  exact ⟨y, hy, hu, hfl, hint, hyu⟩

variable (hx : ∀ q, q ≠ .inf → ∃ w, IsCap I w (x q))

include hx

/-- **The ends of Floer pairs of pants converge to chains of Floer trajectories.** Let Floer pairs
of pants `u k` with asymptotic orbits `x_q` and bounded energy converge on `S` to a Floer pair of
pants `v` with asymptotic orbits `y_q`. Along a subsequence, every end `q` converges to a chain of
Floer trajectories of `H'_q` from `y_q` to `x_q`, along which the action strictly decreases. -/
private theorem exists_subseq_levels {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, IsFloerPairOfPants ω K J x (u k)) {A : ℝ}
    (hA : ∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ A)
    {v : ℝ × ℝ → M} (hy : ∀ q, y q ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1)
    (hv : IsFloerPairOfPants ω K J y v)
    (hconv : ∀ z ∈ thricePuncturedSphereReal, Tendsto (fun k ↦ u k z) atTop (𝓝 (v z))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ q, ∃ (m : ℕ) (σ : Fin m → ℕ → ℝ) (γ : Fin (m + 1) → ℝ → M)
      (w : Fin m → C(ℝ × ℝ, M)), γ 0 = y q ∧ γ (Fin.last m) = x q ∧
      StrictAnti (fun i ↦ contractibleLoopAction ω.val (positiveEndHamiltonian H q) (γ i)) ∧
      (∀ i, Tendsto (σ i) atTop atTop) ∧
      (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
      ∀ i, IsFloerTrajectory ω (positiveEndHamiltonian H q) (Jq q) (γ i.castSucc) (γ i.succ)
          (w i) ∧
        ∀ z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) (positiveEndChart q (p.2 + (σ i p.1, 0))))
          (atTop ×ˢ 𝓝 z) (𝓝 (w i z)) := by
  obtain ⟨N, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e := he.of_le (by simp)
  obtain ⟨hJq, hJqt, hJqp⟩ := hω.contDiffOn_and_tames_and_periodic_of_positiveEndChart hJ hJt hJe
  have hJq₀ := exists_smooth_endStructure hJ₀ hJe
  obtain ⟨-, hA0, hAl⟩ := hω.floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le
    isOpen_thricePuncturedSphereReal.measurableSet (K := fun _ ↦ K)
    (J := fun _ ↦ J) (fun _ ↦ hJt) (fun k ↦ (hu k).isComplexLinearMap)
    (fun k ↦ (hu k).integrableOn) hA
  obtain ⟨δ, ℓ, κ, hδ, key⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart hH
      (fun q ↦ (hHs q).of_le (by norm_num)) (fun q α ↦ (hJq q α).of_le (by norm_num)) hJqt hJqp he₁
      hemb.injective (fun p ↦ injective_mvfderiv_iff.2 (hde p)) hnd
  obtain ⟨φ, hφ, hlevels⟩ := key (T₀ := max T₀ 2) (K := fun _ ↦ K)
    (J := fun _ ↦ J)
    (fun _ q w x hw ↦ hKH q w x ((le_max_left _ _).trans hw))
    (fun _ q s t x hs ↦ hJe q s t x ((le_max_left _ _).trans hs))
    (fun k ↦ (hu k).contMDiffOn hω hK hJ) (fun k ↦ (hu k).isComplexLinearMap) hA0 hAl
    (fun q ↦ (hu 0).mem_periodicSolutions hω hK hKH hH hHs hJ hJt hJe q)
    fun k q ↦ (hemb.continuous.tendsto _).comp ((hu k).tendsto_apply q 0)
  refine ⟨φ, hφ, fun q ↦ ?_⟩
  obtain ⟨m, σ, hσ, htop, hb, hheavy, -, γ, Z, w₀, hγm, hγ, hlev, hbase⟩ :=
    hlevels q strictMono_id
  have hcap (k : ℕ) := (hu (φ k)).exists_isCap_apply hω hK hJ hx q zero_le_one
  -- Every level extends to a Floer trajectory, which depends on `s`.
  have hw (i : Fin m) := by
    obtain ⟨-, -, -, -, hc, -, -, -, hbot, -, htop', -⟩ := hlev i
    exact exists_isFloerTrajectory_of_tendsto hω hωe hK hKH hH hHs hJ hJt hJ₀ hJe
      (fun k ↦ hu (φ k)) (fun k ↦ hA (φ k)) q hcap (htop i) (w₀ := w₀ i)
      (B := (Z i).image Prod.fst) (fun s hs t ↦ hemb.isEmbedding.tendsto_nhds_iff.2 <|
        hc.tendsto_at (show ((s, t).1, Int.fract (s, t).2) ∉ Z i from fun h ↦
          hs (Finset.mem_image_of_mem _ h)))
      hemb.isEmbedding (continuous_of_mem_periodicSolutions (hγ _))
      (continuous_of_mem_periodicSolutions (hγ _)) hbot htop'
  choose w hwT hwc hwA using hw
  refine ⟨m, σ, γ, w, hbase strictMono_id (g := v) ?_ (hy q) ?_, hγm,
    Fin.strictAnti_iff_succ_lt.2 fun i ↦ ?_, htop, hσ, fun i ↦ ⟨hwT i, hwc i⟩⟩
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact (hemb.continuous.tendsto _).comp ((hconv _
      (positiveEndChart_mem_thricePuncturedSphereReal hs)).comp hφ.tendsto_atTop)
  · exact (hemb.continuous.tendsto _).comp (hv.tendsto_apply q 0)
  · exact (hwT i).contractibleLoopAction_lt_of_exists_ne hω hωe
      (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) (periodic_positiveEndHamiltonian (hH q))
      (hJq q) (hJqp q) (hJqt q) (hJq₀ q) <|
      exists_apply_ne_of_le_lintegral hω hωe hK hKH hH hHs hJ hJt hJe (fun k ↦ hu (φ k)) q hcap
        (hδ q).1 (hδ q).2.1 (fun k ↦ ((le_max_left _ _).trans (lt_add_one _).le).trans_lt (hb i k))
        (hheavy i) (hwA i)

/-- **Convergence to broken configurations.** Suppose that the one-periodic orbits of the end
Hamiltonians `H'_q` are nondegenerate. A sequence `u k` of Floer pairs of pants with asymptotic
orbits `x_q`, contractible at the two inputs, has a subsequence `φ` which converges to a broken
configuration:

* on `S`, the `u (φ n)` converge locally uniformly to a Floer pair of pants `v` with contractible
  asymptotic orbits `y_q`;
* at every end `q` there are heights `σ i n → ∞`, drifting apart, such that the translates of the
  end by `σ i n` converge locally uniformly to a Floer trajectory `w i` of `H'_q`. These form a
  chain, from `y_q` to `x_q`, of trajectories between orbits `γ i` of strictly decreasing action.

Locally uniform convergence is stated as convergence at `z` along `atTop ×ˢ 𝓝 z`. -/
theorem exists_subseq_tendsto_isFloerPairOfPants {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, IsFloerPairOfPants ω K J x (u k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (y : Puncture → ℝ → M) (v : ℝ × ℝ → M),
      IsFloerPairOfPants ω K J y v ∧ (∀ q, ∃ w, IsCap I w (y q)) ∧
      (∀ z ∈ thricePuncturedSphereReal,
        Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
      ∀ q, ∃ (m : ℕ) (σ : Fin m → ℕ → ℝ) (γ : Fin (m + 1) → ℝ → M) (w : Fin m → C(ℝ × ℝ, M)),
        γ 0 = y q ∧ γ (Fin.last m) = x q ∧
        StrictAnti (fun i ↦ contractibleLoopAction ω.val (positiveEndHamiltonian H q) (γ i)) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        ∀ i, IsFloerTrajectory ω (positiveEndHamiltonian H q) (Jq q) (γ i.castSucc) (γ i.succ)
            (w i) ∧
          ∀ z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦
            u (φ p.1) (positiveEndChart q (p.2 + (σ i p.1, 0)))) (atTop ×ˢ 𝓝 z) (𝓝 (w i z)) := by
  -- The energies are bounded, since the integrated curvatures are.
  obtain ⟨C, -, hC⟩ := hω.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm
    (fun z hz x v ↦ (hK z hz x v).of_le (by simp)) hKH hH (fun q ↦ (hHs q).of_le (by simp))
    isCompact_univ
  have hA (k : ℕ) := (hu k).setIntegral_floerEnergyDensity_le hω hωe hK hKH hH hHs hJ hJt hJ₀ hJe hx
    (neg_le_of_abs_le (hC (u k) (mapsTo_univ _ _)))
  obtain ⟨φ, v, hφ, hv, hvfl, hvint, hconv⟩ :=
    exists_subseq_tendsto_core hω hωe hK hKH hH hHs hJ hJt hJ₀ hJe hu hA
  obtain ⟨y, hy, hvy⟩ := exists_isFloerPairOfPants hω hK hKH hH hHs hJ hJt hJe hnd hv hvfl hvint
  obtain ⟨ψ, hψ, hlev⟩ := exists_subseq_levels hω hωe hK hKH hH hHs hJ hJt hJ₀ hJe hnd hx
    (fun k ↦ hu (φ k)) (fun k ↦ hA (φ k)) hy hvy
    fun z hz ↦ (hconv z hz).comp (tendsto_id.prodMk tendsto_const_nhds)
  refine ⟨φ ∘ ψ, hφ.comp hψ, y, v, hvy, fun q ↦ ?_,
    fun z hz ↦ (hconv z hz).comp (hψ.tendsto_atTop.prodMap tendsto_id), hlev⟩
  -- The orbit `y q` starts the first trajectory of the chain, or it is `x q`.
  obtain ⟨m, σ, γ, w, h0, hm, -, -, -, hw⟩ := hlev q
  obtain ⟨hJq, hJqt, hJqp⟩ := hω.contDiffOn_and_tames_and_periodic_of_positiveEndChart hJ hJt hJe
  rw [← h0]
  cases m with
  | zero => exact hm ▸ (hu 0).exists_isCap hω hωe hK hKH hH hHs hJ hJt hJ₀ hJe hx q
  | succ m =>
    exact (hw 0).1.exists_isCap_left hω (contMDiff_uncurry_positiveEndHamiltonian (hHs q))
      (periodic_positiveEndHamiltonian (hH q)) (hJq q) (hJqp q) (hJqt q)

/-- **Compactness of the moduli space of Floer pairs of pants.** Suppose that the one-periodic
orbits of the end Hamiltonians `H'_q` are nondegenerate, and that the orbits `x_q` at the two inputs
are contractible. If there is no Floer pair of pants with asymptotic orbits `y ≠ x` such that every
`y_q` is joined to `x_q` by a chain of Floer trajectories of `H'_q`, then the moduli space of Floer
pairs of pants with asymptotic orbits `x_q` is compact. -/
theorem isCompact_floerPairOfPantsSpace
    (hbreak : ∀ y ≠ x, (∀ q, Relation.ReflTransGen (fun a b ↦ ∃ w : ℝ × ℝ → M,
        IsFloerTrajectory ω (positiveEndHamiltonian H q) (Jq q) a b w) (y q) (x q)) →
      floerPairOfPantsSpace ω K J y = ∅) :
    IsCompact (floerPairOfPantsSpace ω K J x) := by
  have : MetrizableSpace M := Manifold.metrizableSpace I M
  refine isOpen_thricePuncturedSphereReal.isCompact_setOf_exists_forall_apply_eq fun u hu ↦ ?_
  obtain ⟨φ, hφ, y, v, hv, -, hconv, hlev⟩ :=
    exists_subseq_tendsto_isFloerPairOfPants hω hωe hK hKH hH hHs hJ hJt hJ₀ hJe hnd hx hu
  -- The limit has the asymptotic orbits `x`: otherwise the sequence would break.
  obtain rfl : y = x := by
    by_contra hne
    refine (hbreak y hne fun q ↦ ?_).le hv.restrict_mem
    obtain ⟨m, σ, γ, w, h0, hm, -, -, -, hw⟩ := hlev q
    rw [← h0, ← hm]
    exact Fin.induction .refl (fun i hi ↦ hi.tail ⟨w i, (hw i).1⟩) (Fin.last m)
  exact ⟨φ, hφ, v, hv, hconv⟩

/-- **Compactness from an action gap.** Under the hypotheses of `isCompact_floerPairOfPantsSpace`
on the orbits, let `-C` be a lower bound on the integrated curvature of `K` along the maps of `S`
into `M`. If at no end `q` there is a contractible one-periodic orbit of `H'_q` whose action exceeds
that of `x_q` and is at most `C` minus the sum of the actions of the other two `x_r`, then the
moduli space of Floer pairs of pants with asymptotic orbits `x_q` is compact: the energy does not
suffice for a trajectory to break off. -/
theorem isCompact_floerPairOfPantsSpace_of_forall_notMem_Ioc {C : ℝ}
    (hC : ∀ u : ℝ × ℝ → M, ContinuousOn u thricePuncturedSphereReal →
      -C ≤ ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z))
    (hgap : ∀ q, ∀ z ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1, (∃ w, IsCap I w z) →
      contractibleLoopAction ω.val (positiveEndHamiltonian H q) z ∉
        Ioc (contractibleLoopAction ω.val (positiveEndHamiltonian H q) (x q))
          (C - ∑ r ∈ Finset.univ.erase q,
            contractibleLoopAction ω.val (positiveEndHamiltonian H r) (x r))) :
    IsCompact (floerPairOfPantsSpace ω K J x) := by
  refine isCompact_floerPairOfPantsSpace hω hωe hK hKH hH hHs hJ hJt hJ₀ hJe hnd hx fun y hne hyx ↦
    eq_empty_of_forall_notMem ?_
  rintro f ⟨v, hv, -⟩
  obtain ⟨hJq, hJqt, hJqp⟩ := hω.contDiffOn_and_tames_and_periodic_of_positiveEndChart hJ hJt hJe
  have hy (r : Puncture) :=
    IsFloerTrajectory.eq_or_contractibleLoopAction_lt_of_reflTransGen hω hωe
      (contMDiff_uncurry_positiveEndHamiltonian (hHs r)) (periodic_positiveEndHamiltonian (hH r))
      (hJq r) (hJqp r) (hJqt r) (exists_smooth_endStructure hJ₀ hJe r) (hyx r)
  -- The orbits `y` have at least the actions of the `x`, and the sum of their actions is bounded.
  have hle (r : Puncture) : contractibleLoopAction ω.val (positiveEndHamiltonian H r) (x r) ≤
      contractibleLoopAction ω.val (positiveEndHamiltonian H r) (y r) := by
    rcases hy r with h | h
    exacts [h ▸ le_rfl, h.2.2.le]
  have hsum := hv.sum_contractibleLoopAction_le hω hωe hK hKH hH hHs hJ hJt hJ₀ hJe
    (fun r hr ↦ (hy r).elim (fun h ↦ h ▸ hx r hr) fun h ↦ h.2.1)
    (hC v hv.contMDiffOn_one.continuousOn)
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hne
  obtain ⟨hper, hcap, hlt⟩ := (hy q).resolve_left hq
  refine hgap q (y q) hper hcap ⟨hlt, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)] at hsum
  linarith [Finset.sum_le_sum fun r (_ : r ∈ Finset.univ.erase q) ↦ hle r]

end Nondegenerate

/-! ### The pair-of-pants perturbation

The results above hold in particular for the perturbation `K` built from the `H_q`
(`TauCeti.Floer.pairOfPantsPerturbation`), with every `T₀ ≥ 2`, by
`TauCeti.Floer.contMDiffAt_uncurry_pairOfPantsPerturbation` and
`TauCeti.Floer.pairOfPantsPerturbation_eq_smul_endAngularForm`. Its integrated curvature is bounded
by the Hamiltonians, which makes the bounds explicit. -/

section PairOfPantsPerturbation

variable (hx : ∀ q, q ≠ .inf → ∃ w, IsCap I w (x q)) {B : Puncture → ℝ}
  (hB : ∀ q t x, |H q t x| ≤ B q)

include hx hB

omit hK hKH in
/-- **The energy bound for the pair-of-pants perturbation.** If `|H_q| ≤ B q`, the energy of a Floer
pair of pants for the perturbation built from the `H_q` is at most `∑ B q` minus the sum of the
actions of its asymptotic orbits. -/
theorem IsFloerPairOfPants.setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le
    (hu : IsFloerPairOfPants ω (pairOfPantsPerturbation H) J x u) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) u z ≤
      -(∑ q, contractibleLoopAction ω.val (positiveEndHamiltonian H q) (x q)) + ∑ q, B q :=
  hu.setIntegral_floerEnergyDensity_le (T₀ := max T₀ 2) hω hωe
    (fun _ hz x v ↦ contMDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz x v)
    (fun _ _ x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm ((le_max_right _ _).trans hw) x)
    hH hHs hJ hJt hJ₀ (fun q s t x hs ↦ hJe q s t x ((le_max_left _ _).trans hs)) hx
    (neg_le_of_abs_le (ω.abs_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation_le hH
      (fun q ↦ (hHs q).of_le (by simp)) hB u _))

omit hK hKH in
/-- **Compactness from an action gap, for the pair-of-pants perturbation.** Suppose that the
one-periodic orbits of the end Hamiltonians `H'_q` are nondegenerate, that the orbits `x_q` at the
two inputs are contractible, and that `|H_q| ≤ B q`. If at no end `q` there is a contractible
one-periodic orbit of `H'_q` whose action exceeds that of `x_q` and is at most `∑ B r` minus the sum
of the actions of the other two `x_r`, then the moduli space of Floer pairs of pants for the
perturbation built from the `H_q`, with asymptotic orbits `x_q`, is compact. -/
theorem isCompact_floerPairOfPantsSpace_pairOfPantsPerturbation_of_forall_notMem_Ioc
    (hnd : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    (hgap : ∀ q, ∀ z ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1, (∃ w, IsCap I w z) →
      contractibleLoopAction ω.val (positiveEndHamiltonian H q) z ∉
        Ioc (contractibleLoopAction ω.val (positiveEndHamiltonian H q) (x q))
          (∑ r, B r - ∑ r ∈ Finset.univ.erase q,
            contractibleLoopAction ω.val (positiveEndHamiltonian H r) (x r))) :
    IsCompact (floerPairOfPantsSpace ω (pairOfPantsPerturbation H) J x) :=
  isCompact_floerPairOfPantsSpace_of_forall_notMem_Ioc (T₀ := max T₀ 2) hω hωe
    (fun _ hz x v ↦ contMDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz x v)
    (fun _ _ x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm ((le_max_right _ _).trans hw) x)
    hH hHs hJ hJt hJ₀ (fun q s t x hs ↦ hJe q s t x ((le_max_left _ _).trans hs)) hnd hx
    (fun u _ ↦ neg_le_of_abs_le
      (ω.abs_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation_le hH
        (fun q ↦ (hHs q).of_le (by simp)) hB u _)) hgap

end PairOfPantsPerturbation

end Closed

end TauCeti.SmoothTwoForm
