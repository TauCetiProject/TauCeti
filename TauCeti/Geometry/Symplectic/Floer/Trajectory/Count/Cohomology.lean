/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.Graded
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Count.SquareZero
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# Mod-two Floer cohomology of a closed symplectic manifold

Let `(M, σ)` be a closed connected symplectic manifold of dimension `2n`, let `H` be a smooth
Hamiltonian of period one with nondegenerate one-periodic orbits, and let `J_t` be a smooth periodic
family of almost complex structures tamed by `σ`. The Floer chains of `H` modulo two are the
completed combinations of the capped contractible orbits of `H`, on which the Floer differential
`TauCeti.SmoothTwoForm.floerDifferential` acts. This file defines their cohomology, graded so that
the pair-of-pants product has degree zero.

* **Cochain degree.** A chain has cochain degree `i` if it is supported on the capped orbits of
  degree `μ = n - i` (`TauCeti.SmoothTwoForm.floerCochainGrading`). A completed chain can have
  nonzero components in infinitely many degrees, so the chains are in general not the direct sum of
  the homogeneous pieces.
* **Cohomology.** `TauCeti.SmoothTwoForm.floerCohomology` consists of the cocycles of cochain degree
  `i` modulo the differentials of chains of cochain degree `i - 1`. It is a vector space over
  `ZMod 2` only: recapping by `A` shifts the degree by twice the first Chern number of `A`, so in
  general the Novikov ring does not act on a single degree. Hence the differential is taken here as
  a linear map over `ZMod 2` (`TauCeti.SmoothTwoForm.floerCochainDifferential`).
* **Coboundaries are cocycles** if the differential squares to zero
  (`TauCeti.SmoothTwoForm.coboundaries_floerCochainDifferential_le_cocycles`). If the spaces of
  trajectories of index one are finite up to translation, this is a statement about the parity of
  the numbers of once-broken trajectories
  (`TauCeti.SmoothTwoForm.forall_floerCochainDifferential_floerCochainDifferential_eq_zero_iff`).
* **The lacunary principle.** If the degrees of all capped orbits have the same parity, the
  differential vanishes, and the cohomology in degree `i` is the space of chains of degree `i`
  (`TauCeti.SmoothTwoForm.floerCohomologyEquivOfEven`). Here no regularity of `J` is needed. The
  parity of the degree does not depend on the cap
  (`TauCeti.Floer.CappedOrbit.even_hamiltonianGrading_sub`), so this is a condition on the finitely
  many orbits.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `floerCochainGrading`: the chains of a given cochain degree.
* `floerCochainDifferential`: the Floer differential as a linear map over `ZMod 2`.
* `floerCohomology`: mod-two Floer cohomology in a given cochain degree.
* `floerCohomologyEquivOfEven`: the cohomology if all degrees have the same parity.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `floerCochainDifferential_eq_kernelMap`: the differential is the kernel map of the Floer kernel.
* `floerCochainDifferential_mem_floerCochainGrading`: the differential has cochain degree one.
* `forall_floerCochainDifferential_floerCochainDifferential_eq_zero_iff`: if the spaces of
  trajectories of index one are finite, the differential squares to zero if and only if the numbers
  of once-broken trajectories are even.
* `coboundaries_floerCochainDifferential_le_cocycles`: coboundaries are cocycles if the differential
  squares to zero.
* `floerCochainDifferential_eq_zero_of_even`: the lacunary principle.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on Floer homology of monotone manifolds.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the completed Floer complex and its homology.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on Floer
  cohomology with its products.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer NovikovModule

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : ℝ → M → ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))

/-- **The Floer chains of cochain degree `i`**: the completed chains supported on the capped orbits
`p` with `n - μ(p) = i`, where `2n` is the dimension of the manifold. The definition is reducible,
so that the results on `TauCeti.NovikovModule.gradeBy` apply to it. -/
abbrev floerCochainGrading (i : ℤ) :
    Submodule (ZMod 2) (NovikovModule (ZMod 2)
      (CappedOrbit.hamiltonianAction (c := c) hσ ha hH)) :=
  gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH)
    (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc hH p) i

variable [PathConnectedSpace M]
  (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J t x))
  (hnd : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x 0))

/-- **The mod-two Floer differential over the ground field**: the Floer differential
`TauCeti.SmoothTwoForm.floerDifferential` as a linear map over `ZMod 2` instead of the Novikov ring.
It restricts to the chains of a given cochain degree, on which the Novikov ring does not act in
general. -/
def floerCochainDifferential :
    NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH) →ₗ[ZMod 2]
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH) :=
  kernelMap (C := 0) (fun _ _ h ↦ (hamiltonianAction_lt_of_floerDifferentialKernel_ne_zero ha hHper
      hJ hJper hJt h).le.trans_eq (add_zero _).symm)
    (floerDifferentialKernel_mem_novikovModule hσ ha hc hH hHper hJ hJper hJt hnd)

/-- The differential over the ground field has the values of the Novikov-linear one. -/
theorem floerCochainDifferential_apply
    [Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)]
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH)) :
    floerCochainDifferential hσ ha hc hH hHper hJ hJper hJt hnd f =
      floerDifferential hσ ha hc hH hHper hJ hJper hJt hnd f :=
  (floerDifferential_eq_kernelMap ..).symm

/-- The coefficient of the capped orbit `p₀` in the differential of a chain. The sum has finitely
many nonzero terms. -/
@[simp]
theorem floerCochainDifferential_apply_val
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)) :
    (floerCochainDifferential hσ ha hc hH hHper hJ hJper hJt hnd f).val p₀ =
      ∑ᶠ p₁, f.val p₁ * floerDifferentialKernel hσ hc hH J p₁ p₀ :=
  kernelMap_apply_val ..

/-- The differential over the ground field is the kernel map of the Floer kernel, for any action
bound. So the results on `TauCeti.NovikovModule.kernelMap` apply to it. -/
theorem floerCochainDifferential_eq_kernelMap {C : ℝ}
    (hm : ∀ p₁ p₀, floerDifferentialKernel hσ hc hH J p₁ p₀ ≠ 0 →
      CappedOrbit.hamiltonianAction hσ ha hH p₀ ≤ CappedOrbit.hamiltonianAction hσ ha hH p₁ + C) :
    floerCochainDifferential hσ ha hc hH hHper hJ hJper hJt hnd =
      kernelMap hm (floerDifferentialKernel_mem_novikovModule hσ ha hc hH hHper hJ hJper hJt hnd) :=
  (kernelMap_inj ..).2 rfl

/-- The differential of a capped orbit is its row of the Floer kernel. -/
@[simp]
theorem floerCochainDifferential_ofFinsupp_single_val
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)) :
    (floerCochainDifferential hσ ha hc hH hHper hJ hJper hJt hnd
      (ofFinsupp _ (Finsupp.single p₁ 1))).val = floerDifferentialKernel hσ hc hH J p₁ :=
  kernelMap_ofFinsupp_single_val ..

/-- **The equation `d (d f) = 0` is a parity statement**, for the differential over the ground
field. Suppose that there are finitely many Floer trajectories of index one, up to translation,
between any two capped orbits. Then the differential squares to zero on all completed chains if and
only if the number of once-broken Floer trajectories from `p₀` to `p₁` is even for any capped orbits
`p₁` and `p₀` with `μ(p₀) = μ(p₁) - 2`. The condition on the right gives the hypothesis of
`TauCeti.SmoothTwoForm.coboundaries_floerCochainDifferential_le_cocycles`. -/
theorem forall_floerCochainDifferential_floerCochainDifferential_eq_zero_iff
    (htraj : ∀ p p' : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t),
      (rigidFloerTrajectorySpace hσ hc hH J p.2 p'.2 0).Finite) :
    (∀ f, floerCochainDifferential hσ ha hc hH hHper hJ hJper hJt hnd
        (floerCochainDifferential hσ ha hc hH hHper hJ hJper hJt hnd f) = 0) ↔
      ∀ p₁ p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t),
        CappedOrbit.hamiltonianGrading hσ hc hH p₀ =
          CappedOrbit.hamiltonianGrading hσ hc hH p₁ - 2 →
        Even (Nat.card (OnceBrokenFloerTrajectory hσ hc hH J p₁ p₀)) := by
  have : Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1) :=
    (hσ.isNondegenerate.finite_contractiblePeriodicSolutions_hamiltonianVectorField
      (hH.of_le (by simp)) fun γ hγ ↦ hnd γ (contractiblePeriodicSolutions_subset hγ)).to_subtype
  simp only [floerCochainDifferential_apply]
  exact forall_floerDifferential_floerDifferential_eq_zero_iff hσ ha hc hH hHper hJ hJper hJt hnd
    htraj

/-- **Mod-two Floer cohomology** of a closed connected symplectic manifold in cochain degree `i`:
the completed chains `f` of cochain degree `i` with `d f = 0`, modulo the chains `d g` with `g` of
cochain degree `i - 1`. It is meaningful if the differential squares to zero, which, if the spaces
of trajectories of index one are finite up to translation, is equivalent to the evenness of the
numbers of once-broken trajectories
(`TauCeti.SmoothTwoForm.forall_floerCochainDifferential_floerCochainDifferential_eq_zero_iff`).
The definition is reducible, so that the results on `LinearMap.cohomology` apply to it. -/
abbrev floerCohomology (i : ℤ) : Type _ :=
  (floerCochainDifferential hσ ha hc hH hHper hJ hJper hJt hnd).cohomology
    (floerCochainGrading hσ ha hc hH) i

variable {hσ ha hc hH hHper hJ hJper hJt hnd}

/-- **The Floer differential raises the cochain degree by one.** -/
theorem floerCochainDifferential_mem_floerCochainGrading {i : ℤ}
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH)}
    (hf : f ∈ floerCochainGrading hσ ha hc hH i) :
    floerCochainDifferential hσ ha hc hH hHper hJ hJper hJt hnd f ∈
      floerCochainGrading hσ ha hc hH (i + 1) := by
  refine kernelMap_mem_gradeBy _ _ (fun p₁ p₀ h ↦ ?_) hf
  rw [hamiltonianGrading_eq_of_floerDifferentialKernel_ne_zero h]
  ring

/-- **The Floer coboundaries are cocycles**, if the differential squares to zero on the chains of
cochain degree `i - 1`. -/
theorem coboundaries_floerCochainDifferential_le_cocycles {i : ℤ}
    (hdd : ∀ f ∈ floerCochainGrading hσ ha hc hH (i - 1),
      floerCochainDifferential hσ ha hc hH hHper hJ hJper hJt hnd
        (floerCochainDifferential hσ ha hc hH hHper hJ hJper hJt hnd f) = 0) :
    (floerCochainDifferential hσ ha hc hH hHper hJ hJper hJt hnd).coboundaries
        (floerCochainGrading hσ ha hc hH) i ≤
      (floerCochainDifferential hσ ha hc hH hHper hJ hJper hJt hnd).cocycles
        (floerCochainGrading hσ ha hc hH) i :=
  LinearMap.coboundaries_le_cocycles hdd
    fun _ hf ↦ sub_add_cancel i 1 ▸ floerCochainDifferential_mem_floerCochainGrading hf

/-- **The lacunary principle.** If the degrees of all capped orbits have the same parity, then the
Floer differential vanishes, since it changes the degree by one. -/
theorem floerCochainDifferential_eq_zero_of_even
    (h : ∀ p p' : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t),
      Even (CappedOrbit.hamiltonianGrading hσ hc hH p -
        CappedOrbit.hamiltonianGrading hσ hc hH p')) :
    floerCochainDifferential hσ ha hc hH hHper hJ hJper hJt hnd = 0 := by
  ext f p₀
  rw [floerCochainDifferential_apply_val]
  refine finsum_eq_zero_of_forall_eq_zero fun p₁ ↦ ?_
  by_contra hne
  have hdeg := hamiltonianGrading_eq_of_floerDifferentialKernel_ne_zero (right_ne_zero_of_mul hne)
  obtain ⟨k, hk⟩ := h p₁ p₀
  omega

variable (hJ hJper hJt hnd hHper) in
/-- **Floer cohomology if all degrees have the same parity.** Then there are no nonzero
coboundaries and every chain is a cocycle, so the cohomology in cochain degree `i` is the space of
completed chains of cochain degree `i`. -/
def floerCohomologyEquivOfEven
    (h : ∀ p p' : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t),
      Even (CappedOrbit.hamiltonianGrading hσ hc hH p -
        CappedOrbit.hamiltonianGrading hσ hc hH p')) (i : ℤ) :
    floerCohomology hσ ha hc hH hHper hJ hJper hJt hnd i ≃ₗ[ZMod 2]
      floerCochainGrading hσ ha hc hH i :=
  LinearMap.cohomologyEquivOfEqZero _ i (floerCochainDifferential_eq_zero_of_even h)

/-- `TauCeti.SmoothTwoForm.floerCohomologyEquivOfEven` sends the class of a cocycle to the cocycle
itself. -/
@[simp]
theorem coe_floerCohomologyEquivOfEven_mk
    (h : ∀ p p' : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t),
      Even (CappedOrbit.hamiltonianGrading hσ hc hH p -
        CappedOrbit.hamiltonianGrading hσ hc hH p')) {i : ℤ}
    (f : (floerCochainDifferential hσ ha hc hH hHper hJ hJper hJt hnd).cocycles
      (floerCochainGrading hσ ha hc hH) i) :
    (floerCohomologyEquivOfEven hHper hJ hJper hJt hnd h i (Submodule.Quotient.mk f) :
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH)) = f :=
  LinearMap.coe_cohomologyEquivOfEqZero_mk _ f

/-- The inverse of `TauCeti.SmoothTwoForm.floerCohomologyEquivOfEven` sends a chain to its class. -/
@[simp]
theorem floerCohomologyEquivOfEven_symm_apply
    (h : ∀ p p' : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t),
      Even (CappedOrbit.hamiltonianGrading hσ hc hH p -
        CappedOrbit.hamiltonianGrading hσ hc hH p')) {i : ℤ}
    (f : floerCochainGrading hσ ha hc hH i) :
    (floerCohomologyEquivOfEven hHper hJ hJper hJt hnd h i).symm f =
      Submodule.Quotient.mk ⟨f, LinearMap.mem_cocycles_iff.2
        ⟨by rw [floerCochainDifferential_eq_zero_of_even h, LinearMap.zero_apply], f.property⟩⟩ :=
  LinearMap.cohomologyEquivOfEqZero_symm_apply _ f

end TauCeti.SmoothTwoForm
