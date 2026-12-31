/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Index
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Index
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Structure
import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Monotone.SmallIndex
import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.CapClass.Finite
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# Counting rigid Floer planes in a closed symplectic manifold

Let `(M, σ)` be a closed symplectic manifold of dimension `2n`, and let `K` and `J` be smooth Floer
data on a PSS plane `p` with end sign `ε = ±1`, equal to `H(t) dt` and `J_e(t)` far out on the end,
with `J` tamed by `σ`. A Floer plane (`TauCeti.SmoothTwoForm.IsFloerPlane`) with a contractible
orbit `x` of `H` sweeps out a cap class `κ_u` of `x`. This file sorts the planes of index `0`, the
rigid ones for regular data, by this class, and counts them class by class. So there is one count
for every capped orbit `(x, κ)`. On the negative plane the counts modulo two are the coefficients of
the unit chain (`TauCeti.SmoothTwoForm.planeUnitChain`).

* If there is a rigid plane with the capped orbit `(x, κ)`, then `μ(x, κ) = -ε n` for the grading
  `μ`, and `ε A(x, κ) ≥ -C` for the action `A`, where `-C` is a lower bound of the integrated
  curvature of `K`.
* If the one-periodic orbits of `H` are nondegenerate, then for every `L` only finitely many capped
  orbits with `ε A(x, κ) ≤ L` are those of a Floer plane, of any index. The bound on the action
  bounds the energy, and planes of bounded energy sweep out finitely many cap classes, also if the
  areas of the spherical classes are dense in `ℝ`. No monotonicity is assumed.

The count is `Set.ncard`, which is `0` for an infinite set, so it is the number of planes only when
there are finitely many. For positively spherically monotone manifolds, and data as in
`TauCeti.SmoothTwoForm.isCompact_setOf_isFloerPlane_index_eq_zero`, there are finitely many planes
of index `0` with a given orbit if these planes are isolated. Regular data have isolated rigid
planes, by the implicit function theorem. This is not proved here: isolation is a hypothesis.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `rigidFloerPlaneSpace`: the Floer planes of index `0` with a given orbit and cap class.
* `floerPlaneCount`: their number.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `hamiltonianGrading_eq_of_nonempty_rigidFloerPlaneSpace_negative` and
  `hamiltonianGrading_eq_of_nonempty_rigidFloerPlaneSpace_positive`: the grading of the capped orbit
  of a rigid plane.
* `IsFloerPlane.neg_le_endSign_mul_hamiltonianAction`: the bound on the action.
* `finite_setOf_capClass_eq_and_integral_floerEnergyDensity_le`: finitely many cap classes below
  every level of the energy.
* `finite_setOf_capClass_eq_and_endSign_mul_hamiltonianAction_le`: finitely many capped orbits
  below every level.
* `finite_rigidFloerPlaneSpace`: finiteness of the rigid planes with a given capped orbit in a
  monotone manifold.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  planes of the PSS maps and their counts.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the finiteness condition for the coefficients of
  Floer homology.
-/

public section

open Complex Filter Function MeasureTheory Set Topology AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer Floer.PSSPlane

section Basic

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : ℝ → M → ℝ}
  (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  (p : PSSPlane) (K : ℂ → M → ℂ →L[ℝ] ℝ)
  (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  (κ : OrbitCapClass a c x)

/-- The **space of rigid Floer planes with the capped orbit `(x, κ)`**: the Floer planes of index
`0` with the contractible orbit `x` which sweep out the cap class `κ` of `x`. -/
def rigidFloerPlaneSpace : Set C(ℝ × ℝ, M) :=
  {f | ∃ hu : IsFloerPlane σ p K J x.val f, hu.index a hσ hc hHs = 0 ∧ hu.capClass a c = κ}

/-- The **number of rigid Floer planes with the capped orbit `(x, κ)`**. It is `0` if there are
infinitely many. -/
noncomputable def floerPlaneCount : ℕ :=
  (rigidFloerPlaneSpace hσ hc hHs p K J κ).ncard

/-- The defining equation of `TauCeti.SmoothTwoForm.floerPlaneCount`. -/
theorem floerPlaneCount_def :
    floerPlaneCount hσ hc hHs p K J κ = (rigidFloerPlaneSpace hσ hc hHs p K J κ).ncard :=
  (rfl)

variable {hσ hc hHs p K J κ}

@[simp]
theorem mem_rigidFloerPlaneSpace {f : C(ℝ × ℝ, M)} :
    f ∈ rigidFloerPlaneSpace hσ hc hHs p K J κ ↔
      ∃ hu : IsFloerPlane σ p K J x.val f, hu.index a hσ hc hHs = 0 ∧ hu.capClass a c = κ :=
  Iff.rfl

variable (hσ hc hHs p K J x) in
/-- The spaces of rigid Floer planes with different cap classes of the same orbit are disjoint. -/
theorem pairwise_disjoint_rigidFloerPlaneSpace :
    Pairwise (Disjoint on fun κ : OrbitCapClass a c x ↦ rigidFloerPlaneSpace hσ hc hHs p K J κ) :=
  fun _ _ hκ ↦ disjoint_left.2 fun _ ⟨_, _, h⟩ ⟨_, _, h'⟩ ↦ hκ (h.symm.trans h')

variable (hσ hc hHs p K J x) in
/-- The spaces of rigid Floer planes with the different cap classes of the orbit `x` make up the set
of all Floer planes of index `0` with the orbit `x`. -/
theorem iUnion_rigidFloerPlaneSpace :
    ⋃ κ : OrbitCapClass a c x, rigidFloerPlaneSpace hσ hc hHs p K J κ =
      {f : C(ℝ × ℝ, M) | ∃ hu : IsFloerPlane σ p K J x.val f, hu.index a hσ hc hHs = 0} := by
  ext f
  simp

/-- **The grading of the orbit of a rigid negative plane.** If there is a rigid Floer plane on the
negative plane with the capped orbit `(x, κ)`, then `μ(x, κ) = n`, where `2n` is the dimension of
the manifold. -/
theorem hamiltonianGrading_eq_of_nonempty_rigidFloerPlaneSpace_negative
    (h : (rigidFloerPlaneSpace hσ hc hHs .negative K J κ).Nonempty) :
    CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩ = (Module.finrank ℝ E / 2 : ℕ) := by
  obtain ⟨_, hu, h₀, rfl⟩ := h
  rw [IsFloerPlane.index_negative] at h₀
  exact (sub_eq_zero.1 h₀).symm

/-- **The grading of the orbit of a rigid positive plane.** If there is a rigid Floer plane on the
positive plane with the capped orbit `(x, κ)`, then `μ(x, κ) = -n`, where `2n` is the dimension of
the manifold. -/
theorem hamiltonianGrading_eq_of_nonempty_rigidFloerPlaneSpace_positive
    (h : (rigidFloerPlaneSpace hσ hc hHs .positive K J κ).Nonempty) :
    CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩ = -(Module.finrank ℝ E / 2 : ℕ) := by
  obtain ⟨_, hu, h₀, rfl⟩ := h
  rw [IsFloerPlane.index_positive] at h₀
  exact (neg_eq_of_add_eq_zero_right h₀).symm

/-- A capped orbit with a nonzero count is that of a rigid Floer plane. -/
theorem nonempty_rigidFloerPlaneSpace_of_floerPlaneCount_ne_zero
    (h : floerPlaneCount hσ hc hHs p K J κ ≠ 0) :
    (rigidFloerPlaneSpace hσ hc hHs p K J κ).Nonempty :=
  nonempty_of_ncard_ne_zero h

section Action

variable {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0} {T₀ : ℝ}
  {Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v))
  (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
    K w x = H (p.endCoord w).im x • p.endAngularForm w)
  (hH : Periodic H 1)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJt : ∀ z x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
    J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)

include hK hKH hH hJ hJt hJe

/-- **The action bound for a Floer plane.** If the integrated curvature of `K` along the Floer plane
`u` is at least `-C`, then `ε A(x, κ_u) ≥ -C`, where `ε` is the end sign and `κ_u` is the cap class
of the orbit `x` swept by `u`: the energy of `u` is nonnegative. One constant `C` serves for all
maps `u`, by `exists_abs_integral_hamiltonianCurvature_le_of_eq_smul_pssPlaneEndAngularForm` in
`TauCeti.SmoothTwoForm.IsNondegenerate`. -/
theorem IsFloerPlane.neg_le_endSign_mul_hamiltonianAction {u : ℝ × ℝ → M}
    (hu : IsFloerPlane σ p K J x.val u) {C : ℝ}
    (hC : -C ≤ ∫ z, σ.hamiltonianCurvature (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z)) :
    -C ≤ p.endSign * CappedOrbit.hamiltonianAction hσ ha hHs ⟨x, hu.capClass a c⟩ := by
  have hE := hu.integral_floerEnergyDensity_eq_endSign_mul_action c hσ.isNondegenerate ha hK hKH hH
    hHs hJ hJt hJe
  have h₀ := integral_nonneg_of_ae (μ := volume)
    (.of_forall fun z ↦ hu.floerEnergyDensity_nonneg hσ.isNondegenerate z (hJt z (u z)))
  rw [hE] at h₀
  exact hC.trans (sub_nonneg.1 h₀)

end Action

end Basic

section Finite

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M} {p : PSSPlane}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v))
  (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
    K w x = H (p.endCoord w).im x • p.endAngularForm w)
  (hH : Periodic H 1)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
    J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)
  (hnd : ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (y 0))

include hK hKH hH hHs hJ hJe hnd

/-- **Floer planes of bounded energy sweep out finitely many cap classes** of a given orbit, for
smooth Floer data on a PSS plane as in
`TauCeti.SmoothTwoForm.IsFloerPlane.integral_floerEnergyDensity_eq_endSign_mul_action`, and
nondegenerate one-periodic orbits of the Hamiltonian on the end. The two-form need not be closed. -/
theorem finite_setOf_capClass_eq_and_integral_floerEnergyDensity_le (hω : σ.IsNondegenerate)
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1) (L : ℝ) :
    {κ : OrbitCapClass a c x | ∃ (u : ℝ × ℝ → M) (hu : IsFloerPlane σ p K J x.val u),
      hu.capClass a c = κ ∧
        ∫ z, σ.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z ≤ L}.Finite := by
  have hJe' := (hω.apply_eq_and_contDiffOn_and_tames_and_periodic_endStructure hJ hJt hJe).1
  -- Far out on the end, `K` is the perturbation given by `H`.
  have hKH' (v : ℂ) (z : ℝ × ℝ)
      (hz : Real.exp (2 * Real.pi * max T₀ 2) < ‖equivRealProdCLM.symm z‖) :
      (fun x ↦ K (equivRealProdCLM.symm z) x v) =
        fun x ↦ p.perturbation H (equivRealProdCLM.symm z) x v := by
    rw [p.eq_perturbation_of_exp_le_norm hKH le_rfl hz.le]
  let S := {u : ℝ × ℝ → M // IsFloerPlane σ p K J x.val u ∧
    ∫ z, σ.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z ≤ L}
  have hS (u : S) : IsFloerPlane σ p K J x.val u.val := u.property.1
  have key := hω.finite_range_capClass_of_floer (a := a) (c := c) (T₀ := max T₀ 2) (E₀ := L)
    (v := fun u : S ↦ u.val) (γ := orbitLoop x) p ((hK 1).of_le (by simp))
    ((hK Complex.I).of_le (by simp)) (hKH' 1) (hKH' Complex.I)
    (fun α ↦ (hJ α).of_le (by simp)) hJt hH (hHs.of_le (by simp))
    (fun s t y hs ↦ hJe' s t y ((le_max_left _ _).trans hs))
    (fun y hy ↦ hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
      (hHs.of_le (by simp)) hy (hnd y hy))
    (fun u ↦ (hS u).contMDiff hω hK hJ) (fun u ↦ (hS u).isComplexLinearMap)
    (fun u ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hS u).integrable
        (.of_forall fun z ↦ (hS u).floerEnergyDensity_nonneg hω z (hJt z _))]
      exact ENNReal.ofReal_le_ofReal u.property.2)
    (fun u t ↦ by simpa using (hS u).tendsto t)
    fun u ↦ ⟨_, (hS u).hasLoopLimit hω hK hKH hH hHs hJ hJt hJe⟩
  refine (key.image OrbitCapClass.toSphericalCapClass.symm).subset ?_
  rintro _ ⟨u, hu, rfl, hE⟩
  refine ⟨_, ⟨⟨u, hu, hE⟩, rfl⟩, ?_⟩
  rw [Equiv.symm_apply_eq, hu.capClass_def, toSphericalCapClass_orbitCapClass]

/-- **Finitely many capped orbits below every level are those of a Floer plane.** Let `σ` be a
symplectic form on a closed manifold `M`, and `a` its integral on spherical classes. Let `K` and `J`
be smooth Floer data on the PSS plane `p` with end sign `ε`, equal beyond the height `T₀` of its end
to `H(t) dt` and `J_e(t)`, with `J` tamed by `σ` and nondegenerate one-periodic orbits of `H`. Then
for every `L` only finitely many capped contractible orbits `q` of `H` with `ε A(q) ≤ L` consist of
the orbit of a Floer plane and the cap class swept by it. The areas of the spherical classes may be
dense in `ℝ`, and nothing is assumed of the index of the planes. -/
theorem finite_setOf_capClass_eq_and_endSign_mul_hamiltonianAction_le (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hJt : ∀ z x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) (L : ℝ) :
    {q : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t) |
      (∃ (u : ℝ × ℝ → M) (hu : IsFloerPlane σ p K J q.1.val u), hu.capClass a c = q.2) ∧
        p.endSign * CappedOrbit.hamiltonianAction hσ ha hHs q ≤ L}.Finite := by
  have : Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1) :=
    (hσ.isNondegenerate.finite_contractiblePeriodicSolutions_hamiltonianVectorField
      (hHs.of_le (by simp)) fun γ hγ ↦
        hnd γ (contractiblePeriodicSolutions_subset hγ)).to_subtype
  obtain ⟨B, -, hB⟩ := hσ.isNondegenerate
    |>.exists_abs_integral_hamiltonianCurvature_le_of_eq_smul_pssPlaneEndAngularForm
      ((hK 1).of_le (by simp)) ((hK Complex.I).of_le (by simp)) hKH hH (hHs.of_le (by simp))
      isCompact_univ
  -- The energy is at most `L + B`, so each of the finitely many orbits has finitely many classes.
  refine (finite_iUnion fun x ↦ (finite_setOf_capClass_eq_and_integral_floerEnergyDensity_le
    (a := a) (c := c) hK hKH hH hHs hJ hJe hnd hσ.isNondegenerate hJt x (L + B)).image
      (Sigma.mk x)).subset ?_
  rintro ⟨x, κ⟩ ⟨⟨u, (hu : IsFloerPlane σ p K J x.val u), hκ⟩, hL⟩
  change hu.capClass a c = κ at hκ
  subst hκ
  refine mem_iUnion.2 ⟨x, _, ⟨u, hu, rfl, ?_⟩, rfl⟩
  rw [hu.integral_floerEnergyDensity_eq_endSign_mul_action c hσ.isNondegenerate ha hK hKH hH hHs hJ
    hJt hJe]
  linarith [(abs_le.1 (hB u fun _ ↦ mem_univ _)).1]

end Finite

section Monotone

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M} {p : PSSPlane}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ} {T₀ τ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}

/-- **Finiteness of the counted Floer planes in a monotone manifold.** Let `σ` be positively
spherically monotone, `σ = τ c₁` on spherical classes with `τ > 0`, and let the one-periodic orbits
of `H` be nondegenerate. Suppose that Floer planes and Floer trajectories of `ε H(ε t)` have
nonnegative index and that trajectories of index `0` have equal ends, as for regular data. If the
Floer planes of index `0` with the orbit `x` are isolated, then finitely many of them sweep out a
given cap class of `x`, so `TauCeti.SmoothTwoForm.floerPlaneCount` is their number. -/
theorem finite_rigidFloerPlaneSpace (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (y 0))
    (hτ : 0 < τ) (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s)
    (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v))
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
      J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)
    (hplane : ∀ ⦃y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1⦄
      ⦃v : ℝ × ℝ → M⦄ (hv : IsFloerPlane σ p K J y.val v), 0 ≤ hv.index a hσ hc hHs)
    (hind : ∀ ⦃y₀ y₁ : contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField fun x ↦ p.endSign * H (p.endSign * t) x) 1⦄
      ⦃w : ℝ × ℝ → M⦄ (hw : IsFloerTrajectory σ (fun t x ↦ p.endSign * H (p.endSign * t) x)
        (fun t ↦ Jₑ (p.endSign * t)) y₀.val y₁.val w)
      (κ₀ : OrbitCapClass a c y₀) (κ₁ : OrbitCapClass a c y₁),
      0 ≤ hw.index hσ hc (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) κ₀ κ₁ ∧
        (hw.index hσ hc (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) κ₀ κ₁ = 0 →
          y₀ = y₁))
    (hiso : IsDiscrete {f : C(ℝ × ℝ, M) | ∃ hu : IsFloerPlane σ p K J x.val f,
      hu.index a hσ hc hHs = 0}) (κ : OrbitCapClass a c x) :
    (rigidFloerPlaneSpace hσ hc hHs p K J κ).Finite :=
  ((isCompact_setOf_isFloerPlane_index_eq_zero hσ ha hc hH hHs hnd hτ hmon hK hKH hJ hJt hJe hplane
    (fun _ _ _ hw κ₀ κ₁ ↦ (hind hw κ₀ κ₁).1) fun _ _ _ hw κ₀ κ₁ ↦ (hind hw κ₀ κ₁).2).finite
      hiso).subset fun _ ⟨hu, h₀, _⟩ ↦ ⟨hu, h₀⟩

end Monotone

end TauCeti.SmoothTwoForm
