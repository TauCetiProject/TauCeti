/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Count.Family.Basic
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Count.Map
import TauCeti.Geometry.Symplectic.Floer.Cap.NovikovModule

/-!
# The mod-two operator of a family of continuation data in a closed symplectic manifold

Let `(M, σ)` be a closed connected symplectic manifold of dimension `2n`, and let `(H_p, J_p)` be a
family of continuation data from `(H₀, J₀)` to `(H₁, J₁)` over a compact set `C` of parameters in a
finite-dimensional space `P` (`TauCeti.SmoothTwoForm.IsContinuationDataFamily`), where the
one-periodic orbits of `H₀` and of `H₁` are nondegenerate. This file defines the operator

`(S f)(p₀) = ∑ f(p₁) #{(p, u)}`

from the completed Floer chains of `H₁` modulo two to those of `H₀`, where `(p, u)` runs over the
rigid solutions of the family: `p ∈ C`, and `u` is a continuation cylinder of index `-dim P` for the
data at `p`, which runs from the orbit of `p₀` as `s → -∞` to the orbit of `p₁` as `s → ∞` and for
which the cap of `p₀` is obtained by following that of `p₁` along `u`. The numbers are the counts of
`TauCeti.SmoothTwoForm.continuationCylinderFamilyCount` in the class `0`, read modulo two.

* **The operator is defined.** If the coefficient is nonzero, the energy identity gives
  `𝒜_{H₀}(p₀) ≤ 𝒜_{H₁}(p₁) + B`, where `-B` is a lower bound of the integrated curvatures
  `∫ ∂ₛH_p(u)` for all `p ∈ C`. For fixed `p₁` only finitely many `p₀` of action at least a given
  level have a nonzero coefficient, also if the periods of the action are dense in `ℝ`
  (`TauCeti.SmoothTwoForm.finite_setOf_continuationCylinderFamilyCount_ne_zero_and_area_lt`). So
  the operator is defined on completed chains, and it is linear over the Floer Novikov ring.
* **Filtration and degree.** The operator raises the action filtration by at most `B`, and it lowers
  the cochain degree `n - μ` by `dim P`.
* **The case of a point.** If `P` is a point, the operator is the continuation map
  `TauCeti.SmoothTwoForm.floerContinuationMap`.
* **The case of a path.** If `P = ℝ` and `C = [0, 1]`, the operator has degree `-1` and is the
  candidate for a chain homotopy between the continuation maps `Φ_0` and `Φ_1` of the data at `0`
  and `1`. For consecutive paths the operators add up. If the data at every `p` are regular, in the
  sense that no continuation cylinder has negative index, the operator is zero.

The coefficients are numbers of solutions when these are finite in number, as is expected for
regular families in a monotone manifold. A coefficient for which there are infinitely many is `0` by
convention, and then the operator has no geometric meaning. The construction itself does not need
the finiteness. The homotopy equation `Φ_1 - Φ_0 = d S + S d` for regular paths is not proved here.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `floerContinuationFamilyKernel`: the coefficient of a capped orbit of `H₀` in the image of a
  capped orbit of `H₁`.
* `floerContinuationFamilyMap`: the operator on completed chains.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `floerContinuationFamilyKernel_mem_novikovModule`: the image of a capped orbit is a completed
  combination.
* `floerContinuationFamilyMap_apply_val`: the coefficients of the image of a chain.
* `coeff_coordinates_floerContinuationFamilyMap_basis`: the matrix of the operator.
* `floerContinuationFamilyMap_mem_potentialFiltration`: the shift of the action filtration.
* `floerContinuationFamilyMap_mem_gradeBy`: the operator has degree `-dim P`.
* `continuous_floerContinuationFamilyMap`: continuity.
* `floerContinuationFamilyMap_singleton`: over a point the operator is the continuation map.
* `floerContinuationFamilyMap_union`: additivity in the parameter set.
* `floerContinuationFamilyMap_eq_zero_of_index_nonneg`: the operator vanishes for data without
  continuation cylinders of negative index.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on the chain homotopy between two continuation maps.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the completed Floer complex and its continuation
  maps.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer NovikovModule

section Kernel

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H₀ H₁ : ℝ → M → ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₀))
  (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₁))
  (H : P → ℝ × ℝ → M → ℝ)
  (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (C : Set P)

/-- **The coefficients of the operator of a family of continuation data.** The coefficient of the
capped orbit `p₀` of `H₀` in the image of the capped orbit `p₁` of `H₁` is the number modulo two of
the rigid solutions `(p, u)` of the family over `C` from the orbit of `p₀` to the orbit of `p₁`
whose class relative to the two caps is zero, that is, for which the cap of `p₀` is obtained by
following that of `p₁` along `u`. The number is read as `0` if there are infinitely many, as in
`TauCeti.SmoothTwoForm.continuationCylinderFamilyCount`. -/
def floerContinuationFamilyKernel (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)) : ZMod 2 :=
  continuationCylinderFamilyCount hσ hc hH₀ hH₁ H J C p₀.2 p₁.2 0

/-- The defining equation of `TauCeti.SmoothTwoForm.floerContinuationFamilyKernel`. -/
theorem floerContinuationFamilyKernel_def
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)) :
    floerContinuationFamilyKernel hσ hc hH₀ hH₁ H J C p₁ p₀ =
      continuationCylinderFamilyCount hσ hc hH₀ hH₁ H J C p₀.2 p₁.2 0 :=
  (rfl)

/-- The operator of a family over the empty set of parameters has zero coefficients. -/
@[simp]
theorem floerContinuationFamilyKernel_empty :
    floerContinuationFamilyKernel (a := a) hσ hc hH₀ hH₁ H J ∅ = 0 := by
  ext p₁ p₀
  simp [floerContinuationFamilyKernel_def]

/-- **The coefficients of a family over a point** are the coefficients of the continuation map of
the data at this point. -/
theorem floerContinuationFamilyKernel_singleton (hP : Module.finrank ℝ P = 0) (p : P) :
    floerContinuationFamilyKernel (a := a) hσ hc hH₀ hH₁ H J {p} =
      floerContinuationKernel hσ hc hH₀ hH₁ (H p) (J p) := by
  ext p₁ p₀
  rw [floerContinuationFamilyKernel_def, continuationCylinderFamilyCount_singleton _ _ _ _ _ _ _ _
    _ hP, floerContinuationKernel_def]

variable {hσ hc hH₀ hH₁ H J C}

/-- **The coefficients of the operator of a family are additive in the parameter set**, if for all
capped orbits there are finitely many rigid solutions of class `0` over each of the two parameter
sets, and none over their intersection. -/
theorem floerContinuationFamilyKernel_union {C' : Set P}
    (hd : ∀ (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
      (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)),
      rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J (C ∩ C') p₀.2 p₁.2 0 = ∅)
    (hC : ∀ (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
      (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)),
      (rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C p₀.2 p₁.2 0).Finite)
    (hC' : ∀ (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
      (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)),
      (rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C' p₀.2 p₁.2 0).Finite) :
    floerContinuationFamilyKernel (a := a) hσ hc hH₀ hH₁ H J (C ∪ C') =
      floerContinuationFamilyKernel hσ hc hH₀ hH₁ H J C +
        floerContinuationFamilyKernel hσ hc hH₀ hH₁ H J C' := by
  ext p₁ p₀
  simp only [floerContinuationFamilyKernel_def, Pi.add_apply]
  rw [continuationCylinderFamilyCount_union (hd p₁ p₀) (hC p₁ p₀) (hC' p₁ p₀), Nat.cast_add]

/-- If a coefficient of the operator of a family is nonzero, there is a rigid solution of the family
between the two orbits, of class `0` relative to the two caps. -/
theorem nonempty_rigidContinuationCylinderFamilySpace_of_floerContinuationFamilyKernel_ne_zero
    {p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t)}
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)}
    (h : floerContinuationFamilyKernel hσ hc hH₀ hH₁ H J C p₁ p₀ ≠ 0) :
    (rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C p₀.2 p₁.2 0).Nonempty :=
  nonempty_rigidContinuationCylinderFamilySpace_of_continuationCylinderFamilyCount_ne_zero
    fun h₀ ↦ h (by rw [floerContinuationFamilyKernel_def, h₀, Nat.cast_zero])

/-- **The degree of the coefficients.** If the coefficient of `p₀` in the image of `p₁` under the
operator of a family is nonzero, then `μ(p₀) = μ(p₁) + dim P`. -/
theorem hamiltonianGrading_eq_of_floerContinuationFamilyKernel_ne_zero
    {p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t)}
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)}
    (h : floerContinuationFamilyKernel hσ hc hH₀ hH₁ H J C p₁ p₀ ≠ 0) :
    CappedOrbit.hamiltonianGrading hσ hc hH₀ p₀ =
      CappedOrbit.hamiltonianGrading hσ hc hH₁ p₁ + Module.finrank ℝ P := by
  simpa using hamiltonianGrading_eq_of_nonempty_rigidContinuationCylinderFamilySpace
    (nonempty_rigidContinuationCylinderFamilySpace_of_floerContinuationFamilyKernel_ne_zero h)

/-- **Zero coefficients for data without cylinders of negative index.** If the space `P` of
parameters has positive dimension and, for every `p ∈ C`, all continuation cylinders between
contractible orbits for the data at `p` have nonnegative index, as for regular data, then the
operator of the family has zero coefficients. -/
theorem floerContinuationFamilyKernel_eq_zero_of_index_nonneg (hP : 0 < Module.finrank ℝ P)
    (h : ∀ p ∈ C, ∀ (x₀ : contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1)
      (x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1)
      (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (u : ℝ × ℝ → M)
      (hu : IsFiniteEnergyContinuationCylinder σ (H p) (J p) x₀.val x₁.val u),
        0 ≤ hu.index hσ hc hH₀ hH₁ κ₀ κ₁) :
    floerContinuationFamilyKernel (a := a) hσ hc hH₀ hH₁ H J C = 0 := by
  ext p₁ p₀
  rw [floerContinuationFamilyKernel_def, continuationCylinderFamilyCount_def,
    rigidContinuationCylinderFamilySpace_eq_empty_of_index_nonneg hP fun p hp ↦ h p hp _ _ _ _]
  simp

section Action

variable {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hD : IsContinuationDataFamily hσ.isNondegenerate H₀ H₁ J₀ J₁ C H J)

include hD

/-- **The action bound of the coefficients.** Suppose that for every `p ∈ C` the integrated
curvature `∫ ∂ₛH_p(u)` along every continuous map `u` is at least `-B`. If the coefficient of `p₀`
in the image of `p₁` under the operator of the family is nonzero, then
`𝒜_{H₀}(p₀) ≤ 𝒜_{H₁}(p₁) + B`. -/
theorem hamiltonianAction_le_of_floerContinuationFamilyKernel_ne_zero {B : ℝ}
    (hB : ∀ p ∈ C, ∀ u : ℝ × ℝ → M, Continuous u →
      -B ≤ ∫ z in univ ×ˢ Icc 0 1, σ.hamiltonianCurvature (fun _ _ ↦ 0) (H p) z (u z))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t))
    (h : floerContinuationFamilyKernel hσ hc hH₀ hH₁ H J C p₁ p₀ ≠ 0) :
    CappedOrbit.hamiltonianAction hσ ha hH₀ p₀ ≤
      CappedOrbit.hamiltonianAction hσ ha hH₁ p₁ + B := by
  obtain ⟨r, hr⟩ :=
    nonempty_rigidContinuationCylinderFamilySpace_of_floerContinuationFamilyKernel_ne_zero h
  obtain ⟨hr, hu, -, huA⟩ := mem_rigidContinuationCylinderFamilySpace.1 hr
  have := hu.hamiltonianAction_le_add_area_cylinderClass_add hσ ha (hD.isContinuationData hr) p₀.2
    p₁.2 (hB r.1 hr r.2 hu.contMDiff_one.continuous)
  rwa [huA, map_zero, add_zero] at this

/-- The coefficients of the operator of a compact family satisfy the action bound of
`TauCeti.SmoothTwoForm.hamiltonianAction_le_of_floerContinuationFamilyKernel_ne_zero` for some
`B`. -/
theorem exists_hamiltonianAction_le_of_floerContinuationFamilyKernel_ne_zero
    [FiniteDimensional ℝ P] (hC : IsCompact C) :
    ∃ B : ℝ, ∀ (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
      (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)),
      floerContinuationFamilyKernel hσ hc hH₀ hH₁ H J C p₁ p₀ ≠ 0 →
        CappedOrbit.hamiltonianAction hσ ha hH₀ p₀ ≤
          CappedOrbit.hamiltonianAction hσ ha hH₁ p₁ + B := by
  obtain ⟨B, hB⟩ := hD.exists_forall_abs_setIntegral_hamiltonianCurvature_le hC
  exact ⟨B, hamiltonianAction_le_of_floerContinuationFamilyKernel_ne_zero ha hD
    fun p hp u hu ↦ (abs_le.1 (hB p hp u hu)).1⟩

end Action

section Recapping

variable [PathConnectedSpace M]

variable (hσ hc hH₀ hH₁ H J C)
  (x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1)
  (κ₁ : OrbitCapClass a c x₁)
  (x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1)
  (κ₀ : OrbitCapClass a c x₀)

/-- **The recapping law of the coefficients.** Recapping both orbits by the same class `B` does not
change the coefficients of the operator of a family. -/
@[simp]
theorem floerContinuationFamilyKernel_vadd_vadd (B : SphericalPeriodGroup a c) :
    floerContinuationFamilyKernel hσ hc hH₀ hH₁ H J C ⟨x₁, B +ᵥ κ₁⟩ ⟨x₀, B +ᵥ κ₀⟩ =
      floerContinuationFamilyKernel hσ hc hH₀ hH₁ H J C ⟨x₁, κ₁⟩ ⟨x₀, κ₀⟩ := by
  simp [floerContinuationFamilyKernel_def]

/-- **The coefficients at a recapped output.** Relative to reference caps `κ₁` and `κ₀`, the
coefficient of the output recapped by `B` is the count of rigid solutions of the family in the class
`-B`. -/
theorem floerContinuationFamilyKernel_vadd_right (B : SphericalPeriodGroup a c) :
    floerContinuationFamilyKernel hσ hc hH₀ hH₁ H J C ⟨x₁, κ₁⟩ ⟨x₀, B +ᵥ κ₀⟩ =
      continuationCylinderFamilyCount hσ hc hH₀ hH₁ H J C κ₀ κ₁ (-B) := by
  simpa [floerContinuationFamilyKernel_def] using congrArg (Nat.cast (R := ZMod 2))
    (continuationCylinderFamilyCount_vadd_vadd hσ hc hH₀ hH₁ H J C κ₀ κ₁ 0 B 0)

end Recapping

end Kernel

section Map

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] [PathConnectedSpace M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H₀ H₁ : ℝ → M → ℝ} {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {C : Set P}
  {H : P → ℝ × ℝ → M → ℝ} {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₀))
  (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₁))
  (hD : IsContinuationDataFamily hσ.isNondegenerate H₀ H₁ J₀ J₁ C H J) (hC : IsCompact C)
  (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 0 1) (x 0))
  (hnd₁ : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1) (x 0))

include ha hD hC hnd₀ hnd₁

/-- **The image of a capped orbit is a completed combination.** For a capped orbit `p₁` of `H₁` and
every `T`, only finitely many capped orbits of `H₀` of action at least `T` have a nonzero
coefficient in the image of `p₁` under the operator of a compact family of continuation data. -/
theorem floerContinuationFamilyKernel_mem_novikovModule
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t)) :
    floerContinuationFamilyKernel hσ hc hH₀ hH₁ H J C p₁ ∈
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH₀) :=
  -- The output with its cap changed by `-A` has the count in the class `A` as its coefficient.
  (CappedOrbit.mem_novikovModule_hamiltonianAction_iff hσ ha hH₀
    (fun γ hγ ↦ hnd₀ γ (contractiblePeriodicSolutions_subset hγ)) (fun _ ↦ Classical.arbitrary _)
      _).2 fun _ L ↦ (finite_setOf_continuationCylinderFamilyCount_ne_zero_and_area_lt hnd₀ hnd₁ hσ
        ha hc hH₀ hH₁ hD hC _ p₁.2 L).subset fun A ⟨hne, hL⟩ ↦ ⟨fun h₀ ↦ hne (by
          rw [← Sigma.eta p₁, floerContinuationFamilyKernel_vadd_right, neg_neg, h₀,
            Nat.cast_zero]), hL⟩

variable [Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1)]
  [Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1)]

/-- **The mod-two operator of a compact family of continuation data** on the completed Floer chains
in a closed connected symplectic manifold, from the chains of `H₁` to those of `H₀`, as a linear map
over the Floer Novikov ring. The coefficient of the capped orbit `p₀` in `S f` is the finite sum of
`f(p₁)` times the number of pairs of a parameter `p ∈ C` and a continuation cylinder of index
`-dim P` for the data at `p`, along which the cap of `p₀` is obtained from that of `p₁`
(`TauCeti.SmoothTwoForm.floerContinuationFamilyMap_apply_val`), read as `0` if there are infinitely
many (`TauCeti.SmoothTwoForm.floerContinuationFamilyKernel`). For a path of data, that is, for
`P = ℝ` and `C = [0, 1]`, it is the candidate for a chain homotopy between the continuation maps of
the data at the ends of the path. The smoothness of `H₀` and `H₁` follows from `hD` if `C` is
nonempty; it is a separate hypothesis since the domain and the codomain depend on it. There are
finitely many contractible orbits since they are nondegenerate; this is an instance argument, since
the module structures over the Novikov ring depend on it. -/
def floerContinuationFamilyMap :
    letI := module (R := ZMod 2) (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha hH₁)
    letI := module (R := ZMod 2) (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha hH₀)
    NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH₁) →ₗ[
        NovikovRing (ZMod 2) (a.comp (sphericalClasses M 1).subtype)
          (c.comp (sphericalClasses M 1).subtype)]
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH₀) :=
  novikovKernelMap (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha hH₁)
    (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha hH₀)
    (exists_hamiltonianAction_le_of_floerContinuationFamilyKernel_ne_zero (hc := hc) ha hD
      hC).choose_spec
    (floerContinuationFamilyKernel_mem_novikovModule hσ ha hc hH₀ hH₁ hD hC hnd₀ hnd₁)
    fun B x₁ κ₁ x₀ κ₀ ↦ floerContinuationFamilyKernel_vadd_vadd hσ hc hH₀ hH₁ H J C x₁ κ₁ x₀ κ₀ B

/-- The operator of a family is the kernel map (`TauCeti.NovikovModule.kernelMap`) of its
coefficients, for any constant `B` in the action bound. -/
theorem floerContinuationFamilyMap_eq_kernelMap {B : ℝ}
    (hm : ∀ p₁ p₀, floerContinuationFamilyKernel hσ hc hH₀ hH₁ H J C p₁ p₀ ≠ 0 →
      CappedOrbit.hamiltonianAction hσ ha hH₀ p₀ ≤ CappedOrbit.hamiltonianAction hσ ha hH₁ p₁ + B)
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH₁)) :
    floerContinuationFamilyMap hσ ha hc hH₀ hH₁ hD hC hnd₀ hnd₁ f = kernelMap hm
      (floerContinuationFamilyKernel_mem_novikovModule hσ ha hc hH₀ hH₁ hD hC hnd₀ hnd₁) f := by
  ext p
  rw [floerContinuationFamilyMap, novikovKernelMap_apply, kernelMap_apply_val, kernelMap_apply_val]

/-- The coefficient of the capped orbit `p₀` in the image of a chain under the operator of a family.
The sum has finitely many nonzero terms. -/
@[simp]
theorem floerContinuationFamilyMap_apply_val
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH₁))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)) :
    (floerContinuationFamilyMap hσ ha hc hH₀ hH₁ hD hC hnd₀ hnd₁ f).val p₀ =
      ∑ᶠ p₁, f.val p₁ * floerContinuationFamilyKernel hσ hc hH₀ hH₁ H J C p₁ p₀ := by
  rw [floerContinuationFamilyMap, novikovKernelMap_apply, kernelMap_apply_val]

/-- **The image of a capped orbit.** The image of the capped orbit `p₁` under the operator of a
family, as a chain, has the coefficients `TauCeti.SmoothTwoForm.floerContinuationFamilyKernel` of
`p₁`. -/
@[simp]
theorem floerContinuationFamilyMap_ofFinsupp_single_val
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t)) :
    (floerContinuationFamilyMap hσ ha hc hH₀ hH₁ hD hC hnd₀ hnd₁ (ofFinsupp
      (CappedOrbit.hamiltonianAction (c := c) hσ ha hH₁) (Finsupp.single p₁ 1))).val =
      floerContinuationFamilyKernel hσ hc hH₀ hH₁ H J C p₁ := by
  rw [floerContinuationFamilyMap, novikovKernelMap_apply, kernelMap_ofFinsupp_single_val]

/-- **The matrix of the operator of a family.** Let `κ₁ y` and `κ₀ y` be reference caps of the
orbits `y` of `H₁` and of `H₀`. In the image of the reference capped orbit `(y₁, κ₁ y₁)`, the
coordinate at the orbit `y₀` is a Novikov series whose coefficient at `B` is the count
`TauCeti.SmoothTwoForm.continuationCylinderFamilyCount` in the class `-B` relative to the reference
caps, modulo two. -/
theorem coeff_coordinates_floerContinuationFamilyMap_basis
    (κ₁ : ∀ y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1,
      OrbitCapClass a c y)
    (κ₀ : ∀ y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1,
      OrbitCapClass a c y)
    (y₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1)
    (y₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1)
    (B : SphericalPeriodGroup a c) :
    letI := module (R := ZMod 2) (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha hH₁)
    (coordinates (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha hH₀) κ₀
      (floerContinuationFamilyMap hσ ha hc hH₀ hH₁ hD hC hnd₀ hnd₁
        (basis (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha hH₁) κ₁ y₁)) y₀).coeff B =
      continuationCylinderFamilyCount hσ hc hH₀ hH₁ H J C (κ₀ y₀) (κ₁ y₁) (-B) := by
  rw [floerContinuationFamilyMap, novikovKernelMap_apply, coordinates_kernelMap_basis _ _ _ _
    fun B x₁ κ₁ x₀ κ₀ ↦ floerContinuationFamilyKernel_vadd_vadd hσ hc hH₀ hH₁ H J C x₁ κ₁ x₀ κ₀ B,
    coordinates_coeff]
  exact floerContinuationFamilyKernel_vadd_right hσ hc hH₀ hH₁ H J C y₁ (κ₁ y₁) y₀ (κ₀ y₀) B

/-- **The shift of the action filtration.** Suppose that for every `p ∈ C` the integrated curvature
`∫ ∂ₛH_p(u)` along every continuous map `u` is at least `-B`. The operator of the family sends
chains supported on capped orbits of `H₁` of action at most `T` to chains supported on capped orbits
of `H₀` of action at most `T + B`. -/
theorem floerContinuationFamilyMap_mem_potentialFiltration {B T : ℝ}
    (hB : ∀ p ∈ C, ∀ u : ℝ × ℝ → M, Continuous u →
      -B ≤ ∫ z in univ ×ˢ Icc 0 1, σ.hamiltonianCurvature (fun _ _ ↦ 0) (H p) z (u z))
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH₁)}
    (hf : f ∈ potentialFiltration (ZMod 2)
      (CappedOrbit.hamiltonianAction (c := c) hσ ha hH₁) T) :
    floerContinuationFamilyMap hσ ha hc hH₀ hH₁ hD hC hnd₀ hnd₁ f ∈ potentialFiltration (ZMod 2)
      (CappedOrbit.hamiltonianAction (c := c) hσ ha hH₀) (T + B) := by
  rw [floerContinuationFamilyMap_eq_kernelMap hσ ha hc hH₀ hH₁ hD hC hnd₀ hnd₁
    (hamiltonianAction_le_of_floerContinuationFamilyKernel_ne_zero ha hD hB)]
  exact kernelMap_mem_potentialFiltration _ _ hf

/-- **The operator of a family has degree `-dim P`.** Let the capped orbits of `H₁` and of `H₀` be
graded by the cochain degree `n - μ`, where `2n` is the dimension of the manifold. The image of a
chain of degree `i` has degree `i - dim P`, where `dim P` is `Module.finrank ℝ P`. For a path of
data this is the degree `-1` of a chain homotopy. -/
theorem floerContinuationFamilyMap_mem_gradeBy {i : ℤ}
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH₁)}
    (hf : f ∈ gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH₁)
      (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc hH₁ p) i) :
    floerContinuationFamilyMap hσ ha hc hH₀ hH₁ hD hC hnd₀ hnd₁ f ∈
      gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH₀)
        (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc hH₀ p)
          (i - Module.finrank ℝ P) := by
  rw [floerContinuationFamilyMap, novikovKernelMap_apply, sub_eq_add_neg]
  refine kernelMap_mem_gradeBy _ _ (fun p₁ p₀ h ↦ ?_) hf
  rw [hamiltonianGrading_eq_of_floerContinuationFamilyKernel_ne_zero h]
  ring

/-- The operator of a family is continuous for the topologies given by the action filtrations. -/
theorem continuous_floerContinuationFamilyMap :
    Continuous (floerContinuationFamilyMap hσ ha hc hH₀ hH₁ hD hC hnd₀ hnd₁) := by
  rw [floerContinuationFamilyMap]
  refine Continuous.congr ?_ fun f ↦ (novikovKernelMap_apply _ _ _ _ _ f).symm
  exact continuous_kernelMap _ _

omit hD hC in
/-- **Over a point the operator is the continuation map** of the data at this point
(`TauCeti.SmoothTwoForm.floerContinuationMap`). -/
theorem floerContinuationFamilyMap_singleton (hP : Module.finrank ℝ P = 0) {p : P}
    (hD : IsContinuationDataFamily hσ.isNondegenerate H₀ H₁ J₀ J₁ {p} H J)
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH₁)) :
    floerContinuationFamilyMap hσ ha hc hH₀ hH₁ hD isCompact_singleton hnd₀ hnd₁ f =
      floerContinuationMap hσ ha hc (hD.isContinuationData (mem_singleton p)) hnd₀ hnd₁ f := by
  ext p₀
  rw [floerContinuationFamilyMap_apply_val, floerContinuationMap_apply_val,
    floerContinuationFamilyKernel_singleton hσ hc hH₀ hH₁ H J hP]

omit hD in
/-- **The operator of a family is additive in the parameter set**, if for all capped orbits there
are finitely many rigid solutions of class `0` over each of the two parameter sets, and none over
their intersection. For consecutive intervals of a path, this is the operator of the concatenation
of two paths. -/
theorem floerContinuationFamilyMap_union {C' : Set P} (hC' : IsCompact C')
    (hD : IsContinuationDataFamily hσ.isNondegenerate H₀ H₁ J₀ J₁ (C ∪ C') H J)
    (hd : ∀ (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
      (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)),
      rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J (C ∩ C') p₀.2 p₁.2 0 = ∅)
    (hfin : ∀ (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
      (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)),
      (rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C p₀.2 p₁.2 0).Finite)
    (hfin' : ∀ (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
      (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)),
      (rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C' p₀.2 p₁.2 0).Finite)
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH₁)) :
    floerContinuationFamilyMap hσ ha hc hH₀ hH₁ hD (hC.union hC') hnd₀ hnd₁ f =
      floerContinuationFamilyMap hσ ha hc hH₀ hH₁ (hD.mono subset_union_left) hC hnd₀ hnd₁ f +
        floerContinuationFamilyMap hσ ha hc hH₀ hH₁ (hD.mono subset_union_right) hC' hnd₀ hnd₁
          f := by
  obtain ⟨B, hB⟩ := exists_hamiltonianAction_le_of_floerContinuationFamilyKernel_ne_zero
    (hc := hc) (hH₀ := hH₀) (hH₁ := hH₁) ha (hD.mono subset_union_left) hC
  obtain ⟨B', hB'⟩ := exists_hamiltonianAction_le_of_floerContinuationFamilyKernel_ne_zero
    (hc := hc) (hH₀ := hH₀) (hH₁ := hH₁) ha (hD.mono subset_union_right) hC'
  ext p₀
  simp only [Submodule.coe_add, Pi.add_apply, floerContinuationFamilyMap_apply_val,
    floerContinuationFamilyKernel_union hd hfin hfin', mul_add]
  exact finsum_add_distrib (finite_support_mul_kernelMap hB f p₀)
    (finite_support_mul_kernelMap hB' f p₀)

/-- **The operator vanishes for data without cylinders of negative index.** If the space `P` of
parameters has positive dimension and, for every `p ∈ C`, all continuation cylinders between
contractible orbits for the data at `p` have nonnegative index, as for regular data, then the
operator of the family is zero. In particular the operator of a constant path of regular data is
zero. -/
theorem floerContinuationFamilyMap_eq_zero_of_index_nonneg (hP : 0 < Module.finrank ℝ P)
    (h : ∀ p ∈ C, ∀ (x₀ : contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1)
      (x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1)
      (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (u : ℝ × ℝ → M)
      (hu : IsFiniteEnergyContinuationCylinder σ (H p) (J p) x₀.val x₁.val u),
        0 ≤ hu.index hσ hc hH₀ hH₁ κ₀ κ₁)
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH₁)) :
    floerContinuationFamilyMap hσ ha hc hH₀ hH₁ hD hC hnd₀ hnd₁ f = 0 := by
  ext p₀
  simp [floerContinuationFamilyKernel_eq_zero_of_index_nonneg hP h]

end Map

end TauCeti.SmoothTwoForm
