/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.AlmostComplex
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.ModuliSpace
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.ModuliSpace.Count.Support

/-!
# Counting rigid solutions of the capping family in a closed symplectic manifold

Let `(M, σ)` be a closed symplectic manifold of dimension `2n`. Capping the input end `1` of the
pair of pants leaves the plane `ℂ ∖ {0}`, with one input end at `0` and one output end at `∞`. For
a family of Floer data `K_L` and `J_L` on it, parametrized by `L ∈ ℝ`, and contractible one-periodic
orbits `x` at the input and `y` at the output with cap classes `κ` and `κ'`, the space of pairs
`(L, u)` of a parameter and a Floer solution `u` with these orbits has expected dimension one more
than the index of `u` (`TauCeti.SmoothTwoForm.IsFloerPuncturedSphere.cappingIndex`), so a pair is
rigid if this index is `-1`. This file sorts the rigid pairs with `L` in a set `P` by the class `A`
of `u` in the period group (`TauCeti.SmoothTwoForm.IsFloerPuncturedSphere.cappingClass`), and counts
them class by class.

For the capping family, which plumbs the negative plane with Hamiltonian `H_1` into the input end
`1` along a neck of length `L`, and `P` a half-line `[L₀, ∞)` with `L₀ > 4`, these counts are the
candidate coefficients of a homotopy between the operation counted at the neck length `L₀` and the
product with the unit chain, which is the limit `L → ∞`. Neither the chain homotopy equation nor
this limit is proved here.

* If the class `A` contains a rigid pair, then `μ(y, κ') = 2 c₁(A) + μ(x, κ) + 1` for the gradings
  `μ`.
* Recapping the orbits shifts the class: the count in the class `A` for the caps `B + κ` and
  `B' + κ'` is the count in the class `A + B - B'` for the original caps.
* For the capping family and nondegenerate orbits, only finitely many classes of area less than a
  given `Λ` have a nonzero count, for every set `P` of neck lengths `L > 4`, compact or not, and
  also if the areas of the spherical classes are dense in `ℝ`.

The count is `Set.ncard`, which is `0` for an infinite set, so it is the number of rigid pairs only
when there are finitely many. That there are finitely many for regular data is not proved here.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `rigidCappingSpace`: the rigid pairs `(L, u)` of class `A` with `L ∈ P`.
* `cappingCount`: their number.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `hamiltonianGrading_eq_of_nonempty_rigidCappingSpace`: the grading of the output.
* `rigidCappingSpace_vadd_vadd` and `cappingCount_vadd_vadd`: the recapping laws.
* `finite_setOf_cappingCount_ne_zero_and_area_lt`: finitely many classes with a nonzero count below
  every area level, for the capping family.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product and the counts of solutions by their classes.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

section Basic

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H Hout : ℝ → M → ℝ} (hσ : σ.IsSymplectic)
  (hc : ∀ p b, ch (hurewiczIntHom M p 1 b) = hσ.isNondegenerate.firstChernHom p b)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
  (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry Hout))
  (P : Set ℝ) (K : ℝ → ℂ → M → ℂ →L[ℝ] ℝ)
  (J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
  (κ : OrbitCapClass a ch x) (κ' : OrbitCapClass a ch y) (A : SphericalPeriodGroup a ch)

/-- The **space of rigid pairs of class `A` on the capped plane** over the parameters `L ∈ P`: the
pairs `(L, u)` of a parameter `L ∈ P` and a map `u : ℂ ∖ {0} → M` which is a Floer solution for
`K_L` and `J_L` with contractible orbits `x` at the input and `y` at the output, of index `-1`, and
of class `A` relative to the cap classes `κ` and `κ'` of the orbits. -/
def rigidCappingSpace : Set (ℝ × C(movingEndsDomain fun _ : Unit ↦ 0, M)) :=
  {f | f.1 ∈ P ∧ ∃ (u : ℝ × ℝ → M)
    (hu : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1) (K f.1) (J f.1)
      (fun _ ↦ x.val) y.val u),
    hu.cappingIndex hσ hc hHs hHouts κ κ' = -1 ∧ hu.cappingClass κ κ' = A ∧ ∀ z, f.2 z = u z}

/-- The **number of rigid pairs of class `A` on the capped plane** over the parameters `L ∈ P`, with
contractible orbits `x` and `y`, relative to the cap classes `κ` and `κ'` of the orbits. It is `0`
if there are infinitely many. -/
noncomputable def cappingCount : ℕ :=
  (rigidCappingSpace hσ hc hHs hHouts P K J κ κ' A).ncard

/-- The defining equation of `TauCeti.SmoothTwoForm.cappingCount`. -/
theorem cappingCount_def : cappingCount hσ hc hHs hHouts P K J κ κ' A =
    (rigidCappingSpace hσ hc hHs hHouts P K J κ κ' A).ncard :=
  (rfl)

variable {hσ hc hHs hHouts P K J κ κ' A}

@[simp]
theorem mem_rigidCappingSpace {f : ℝ × C(movingEndsDomain fun _ : Unit ↦ 0, M)} :
    f ∈ rigidCappingSpace hσ hc hHs hHouts P K J κ κ' A ↔ f.1 ∈ P ∧ ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1) (K f.1) (J f.1)
        (fun _ ↦ x.val) y.val u),
      hu.cappingIndex hσ hc hHs hHouts κ κ' = -1 ∧ hu.cappingClass κ κ' = A ∧ ∀ z, f.2 z = u z :=
  Iff.rfl

/-- The pair of a parameter `L` and the restriction to the capped plane of a Floer solution `u` lies
in the rigid space of class `A` exactly when `L ∈ P` and `u` has index `-1` and class `A`. -/
theorem mem_rigidCappingSpace_iff_of_forall_apply_eq
    {f : ℝ × C(movingEndsDomain fun _ : Unit ↦ 0, M)} {u : ℝ × ℝ → M} (h : ∀ z, f.2 z = u z)
    (hu : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1) (K f.1) (J f.1)
      (fun _ ↦ x.val) y.val u) :
    f ∈ rigidCappingSpace hσ hc hHs hHouts P K J κ κ' A ↔
      f.1 ∈ P ∧ hu.cappingIndex hσ hc hHs hHouts κ κ' = -1 ∧ hu.cappingClass κ κ' = A := by
  refine and_congr_right fun _ ↦ ⟨fun ⟨v, hv, hv₁, hvA, hfv⟩ ↦ ?_, fun ⟨h₁, hA⟩ ↦
    ⟨u, hu, h₁, hA, h⟩⟩
  have huv : EqOn u v (movingEndsDomain fun _ : Unit ↦ 0) :=
    fun z hz ↦ (h ⟨z, hz⟩).symm.trans (hfv ⟨z, hz⟩)
  exact ⟨(hu.cappingIndex_congr hσ hc hHs hHouts hv huv κ κ').trans hv₁,
    (hu.cappingClass_congr hv huv κ κ').trans hvA⟩

variable (hσ hc hHs hHouts P K J κ κ') in
/-- The spaces of rigid pairs of different classes are disjoint. -/
theorem pairwise_disjoint_rigidCappingSpace :
    Pairwise (Disjoint on rigidCappingSpace hσ hc hHs hHouts P K J κ κ') := by
  refine fun A A' hA ↦ disjoint_left.2 fun f ⟨_, u, hu, _, huA, hf⟩ hf' ↦ hA ?_
  exact huA.symm.trans ((mem_rigidCappingSpace_iff_of_forall_apply_eq hf hu).1 hf').2.2

/-- **The grading of the output of a rigid pair.** If the class `A` contains a rigid pair on the
capped plane, then `μ(y, κ') = 2 c₁(A) + μ(x, κ) + 1`. -/
theorem hamiltonianGrading_eq_of_nonempty_rigidCappingSpace
    (h : (rigidCappingSpace hσ hc hHs hHouts P K J κ κ' A).Nonempty) :
    CappedOrbit.hamiltonianGrading hσ hc hHouts ⟨y, κ'⟩ =
      2 * PeriodGroup.chern _ _ A + CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩ + 1 := by
  obtain ⟨_, -, u, hu, h₁, rfl, -⟩ := h
  rw [hu.cappingIndex_def] at h₁
  linarith

/-- A class with a nonzero count contains a rigid pair. -/
theorem nonempty_rigidCappingSpace_of_cappingCount_ne_zero
    (h : cappingCount hσ hc hHs hHouts P K J κ κ' A ≠ 0) :
    (rigidCappingSpace hσ hc hHs hHouts P K J κ κ' A).Nonempty :=
  nonempty_of_ncard_ne_zero h

section Recapping

variable [PathConnectedSpace M]

variable (hσ hc hHs hHouts P K J κ κ' A)

/-- **The recapping law of the rigid spaces.** The rigid pairs of class `A` relative to the cap
classes `B + κ` and `B' + κ'` are those of class `A + B - B'` relative to `κ` and `κ'`. -/
@[simp]
theorem rigidCappingSpace_vadd_vadd (B B' : SphericalPeriodGroup a ch) :
    rigidCappingSpace hσ hc hHs hHouts P K J (B +ᵥ κ) (B' +ᵥ κ') A =
      rigidCappingSpace hσ hc hHs hHouts P K J κ κ' (A + B - B') := by
  ext f
  simp only [mem_rigidCappingSpace]
  refine and_congr_right' <| exists₂_congr fun u hu ↦ ?_
  rw [hu.cappingIndex_eq_cappingIndex hσ hc hHs hHouts _ κ _ κ', hu.cappingClass_vadd_vadd]
  exact and_congr_right' <| and_congr_left' ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩

/-- **The recapping law of the counts.** The count in the class `A` relative to the cap classes
`B + κ` and `B' + κ'` is the count in the class `A + B - B'` relative to `κ` and `κ'`. -/
@[simp]
theorem cappingCount_vadd_vadd (B B' : SphericalPeriodGroup a ch) :
    cappingCount hσ hc hHs hHouts P K J (B +ᵥ κ) (B' +ᵥ κ') A =
      cappingCount hσ hc hHs hHouts P K J κ κ' (A + B - B') := by
  rw [cappingCount_def, cappingCount_def, rigidCappingSpace_vadd_vadd]

end Recapping

end Basic

section Finite

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {P : Set ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Ja Jb : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jr : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H zero t)) 1}
  {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H inf t)) 1}

/-- **Finitely many classes of the capping family below every area level have a nonzero count.** Let
`σ` be a symplectic form on a closed manifold `M`, and `a` its integral on spherical classes. Let
the one-periodic orbits of the smooth Hamiltonians `H r` of period one be nondegenerate, and let
`J_L` be almost complex structures for the capping family. Then for all contractible orbits `x` and
`y` with cap classes `κ` and `κ'`, every set `P` of neck lengths `L > 4` and every `Λ` only finitely
many classes `A` of area less than `Λ` have a nonzero count over `P`. Only finitely many of these
classes contain a solution at all, by
`TauCeti.SmoothTwoForm.finite_setOf_cappingClass_eq_and_area_lt`. -/
theorem finite_setOf_cappingCount_ne_zero_and_area_lt (hσ : σ.IsSymplectic)
    (ha : ∀ p b, a (hurewiczIntHom M p 1 b) = sphereIntegralHom p hσ₁ hdσ b)
    (hc : ∀ p b, ch (hurewiczIntHom M p 1 b) = hσ.isNondegenerate.firstChernHom p b)
    (hP : P ⊆ Ioi 4) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H r)))
    (hJ : IsCappingStructure hσ.isNondegenerate J Ja Jb Jr T₀)
    (hnd : ∀ r, ∀ p ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H r t)) 0 1) (p 0))
    (κ : OrbitCapClass a ch x) (κ' : OrbitCapClass a ch y) (Λ : ℝ) :
    {A | cappingCount hσ hc (hHs zero) (hHs inf) P
        (plumbedPerturbation (Pi.single inf (H one)) H one) J κ κ' A ≠ 0 ∧
      PeriodGroup.area _ _ A < Λ}.Finite := by
  refine (finite_setOf_cappingClass_eq_and_area_lt hσ ha hH hHs hJ hnd κ κ' Λ).subset
    fun A ⟨hA, hΛ⟩ ↦ ⟨?_, hΛ⟩
  obtain ⟨f, hf, u, hu, -, huA, -⟩ := nonempty_rigidCappingSpace_of_cappingCount_ne_zero hA
  exact ⟨f.1, hP hf, u, hu, huA⟩

end Finite

end TauCeti.SmoothTwoForm
