/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.ModuliSpace.Count.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Index
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Index
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Support
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Monotone.SmallIndex

/-!
# Counting rigid Floer pairs of pants in a closed symplectic manifold

Let `(M, σ)` be a closed symplectic manifold and `K`, `J` Floer data on the pair of pants
`S = ℂ ∖ {0, 1}`, with contractible one-periodic orbits `x_q` at the three ends and cap classes
`κ_q` of the orbits. A Floer pair of pants is rigid if its index
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.index`) is zero. This file sorts the rigid Floer pairs
of pants by their class `A` in the period group relative to the `κ_q`
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`), and counts them class by class. The
counts `n(x_0, x_1; x_∞; A)` are the coefficients of the pair-of-pants product on Floer homology.

* If the class `A` contains a rigid solution, then
  `μ(x_∞, κ_∞) = 2 c₁(A) + μ(x_0, κ_0) + μ(x_1, κ_1) - n` for the gradings `μ`, where `2n` is the
  dimension of `M`.
* Recapping the orbits by classes `B_q` shifts the class: the count in the class `A` becomes the
  count in the class `A + B_0 + B_1 - B_∞` for the original caps.
* For smooth tame data with nondegenerate orbits, only finitely many classes of area less than a
  given `L` have a nonzero count, also if the areas of the spherical classes are dense in `ℝ`.

The first two facts are the case `c = 0` of those for solutions whose output end is recentred at `c`
(`TauCeti.SmoothTwoForm.recenteredPairOfPantsCount`), and are deduced from them.

The count is `Set.ncard`, which is `0` for an infinite set, so it is the number of solutions only
when there are finitely many. This file proves the finiteness for positively spherically monotone
manifolds, for data as in `TauCeti.SmoothTwoForm.isCompact_setOf_isFloerPairOfPants_index_eq_zero`,
if the rigid solutions are isolated. In that case the rigid solutions with given orbits all have the
same class, so one coefficient at most is nonzero, and it is the number of all rigid solutions.
Regular data have isolated rigid solutions: see
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Finite`. In this file isolation is
a hypothesis.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `rigidFloerPairOfPantsSpace`: the rigid Floer pairs of pants of class `A`.
* `pairOfPantsCount`: their number.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `rigidRecenteredFloerPairOfPantsSpace_zero` and `recenteredPairOfPantsCount_zero`: these are the
  spaces and the counts of solutions recentred at `0`.
* `hamiltonianGrading_eq_of_nonempty_rigidFloerPairOfPantsSpace`: the grading of the output.
* `rigidFloerPairOfPantsSpace_vadd` and `pairOfPantsCount_vadd`: the recapping laws.
* `finite_setOf_pairOfPantsCount_ne_zero_and_area_lt`: finitely many classes with a nonzero count
  below every area level.
* `finite_rigidFloerPairOfPantsSpace`: finiteness of the rigid solutions in a monotone manifold.
* `pairOfPantsCount_eq_ncard_of_ne_zero`: in a monotone manifold a nonzero coefficient counts all
  rigid solutions.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the pair-of-pants product.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  coefficients of the product over the Novikov ring.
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
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ}
  (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (K : ℂ → M → ℂ →L[ℝ] ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  (κ : ∀ q, OrbitCapClass a c (x q)) (A : SphericalPeriodGroup a c)

/-- The **space of rigid Floer pairs of pants of class `A`**: the maps `S → M` which are Floer pairs
of pants of index `0` with contractible orbits `x_q`, and of class `A` relative to the cap classes
`κ_q` of the orbits. It is a subset of `TauCeti.SmoothTwoForm.floerPairOfPantsSpace`. -/
def rigidFloerPairOfPantsSpace : Set C(thricePuncturedSphereReal, M) :=
  {f | ∃ (u : ℝ × ℝ → M)
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
    hu.index hσ hc hHs κ = 0 ∧ hu.productClass κ = A ∧ ∀ z, f z = u z}

/-- The **number of rigid Floer pairs of pants of class `A`** with contractible orbits `x_q`,
relative to the cap classes `κ_q` of the orbits. It is `0` if there are infinitely many. -/
noncomputable def pairOfPantsCount : ℕ :=
  (rigidFloerPairOfPantsSpace hσ hc hHs K J κ A).ncard

/-- The defining equation of `TauCeti.SmoothTwoForm.pairOfPantsCount`. -/
theorem pairOfPantsCount_def : pairOfPantsCount hσ hc hHs K J κ A =
    (rigidFloerPairOfPantsSpace hσ hc hHs K J κ A).ncard :=
  (rfl)

/-- **Without recentring the rigid solutions are the rigid Floer pairs of pants.** -/
@[simp]
theorem rigidRecenteredFloerPairOfPantsSpace_zero (h₀ : |(0 : ℝ)| ≤ 1) :
    rigidRecenteredFloerPairOfPantsSpace hσ hc hHs K J h₀ κ A =
      rigidFloerPairOfPantsSpace hσ hc hHs K J κ A := by
  ext f
  rw [mem_rigidRecenteredFloerPairOfPantsSpace]
  refine exists_congr fun u ↦ ⟨fun ⟨hu, h⟩ ↦ ⟨isRecenteredFloerPairOfPants_zero_iff.1 hu, ?_⟩,
    fun ⟨hu, h⟩ ↦ ⟨isRecenteredFloerPairOfPants_zero_iff.2 hu, ?_⟩⟩
  · rwa [← hu.index_zero hσ hc hHs, ← hu.productClass_zero]
  · rwa [IsRecenteredFloerPairOfPants.index_zero, IsRecenteredFloerPairOfPants.productClass_zero]

/-- **Without recentring the count is the number of rigid Floer pairs of pants.** -/
@[simp]
theorem recenteredPairOfPantsCount_zero (h₀ : |(0 : ℝ)| ≤ 1) :
    recenteredPairOfPantsCount hσ hc hHs K J h₀ κ A = pairOfPantsCount hσ hc hHs K J κ A := by
  rw [recenteredPairOfPantsCount_def, rigidRecenteredFloerPairOfPantsSpace_zero,
    pairOfPantsCount_def]

variable {hσ hc hHs K J κ A}

@[simp]
theorem mem_rigidFloerPairOfPantsSpace {f : C(thricePuncturedSphereReal, M)} :
    f ∈ rigidFloerPairOfPantsSpace hσ hc hHs K J κ A ↔ ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
      hu.index hσ hc hHs κ = 0 ∧ hu.productClass κ = A ∧ ∀ z, f z = u z :=
  Iff.rfl

/-- The restriction to `S` of a Floer pair of pants `u` lies in the rigid space of class `A` exactly
when `u` has index `0` and class `A`. -/
theorem mem_rigidFloerPairOfPantsSpace_iff_of_forall_apply_eq
    {f : C(thricePuncturedSphereReal, M)} {u : ℝ × ℝ → M} (h : ∀ z, f z = u z)
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) :
    f ∈ rigidFloerPairOfPantsSpace hσ hc hHs K J κ A ↔
      hu.index hσ hc hHs κ = 0 ∧ hu.productClass κ = A := by
  have hu' := isRecenteredFloerPairOfPants_zero_iff.2 hu
  rw [← rigidRecenteredFloerPairOfPantsSpace_zero hσ hc hHs K J κ A (by simp),
    mem_rigidRecenteredFloerPairOfPantsSpace_iff_of_forall_apply_eq h hu', hu'.index_zero,
    hu'.productClass_zero]

variable (hσ hc hHs K J κ A) in
/-- Rigid Floer pairs of pants are points of the moduli space of all Floer pairs of pants. -/
theorem rigidFloerPairOfPantsSpace_subset : rigidFloerPairOfPantsSpace hσ hc hHs K J κ A ⊆
    floerPairOfPantsSpace σ K J fun q t ↦ (x q).val (q.endSign * t) :=
  fun _ ⟨u, hu, _, _, h⟩ ↦ mem_floerPairOfPantsSpace.2 ⟨u, hu, h⟩

variable (hσ hc hHs K J κ) in
/-- The spaces of rigid Floer pairs of pants of different classes are disjoint. -/
theorem pairwise_disjoint_rigidFloerPairOfPantsSpace :
    Pairwise (Disjoint on rigidFloerPairOfPantsSpace hσ hc hHs K J κ) := by
  refine fun A A' hA ↦ disjoint_left.2 fun f ⟨u, hu, _, huA, hf⟩ hf' ↦ hA ?_
  exact huA.symm.trans ((mem_rigidFloerPairOfPantsSpace_iff_of_forall_apply_eq hf hu).1 hf').2

variable (hσ hc hHs K J κ) in
/-- The spaces of rigid Floer pairs of pants of the different classes make up the set of all Floer
pairs of pants of index `0`. -/
theorem iUnion_rigidFloerPairOfPantsSpace :
    ⋃ A, rigidFloerPairOfPantsSpace hσ hc hHs K J κ A =
      {f : C(thricePuncturedSphereReal, M) | ∃ (u : ℝ × ℝ → M)
        (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
        hu.index hσ hc hHs κ = 0 ∧ ∀ z, f z = u z} := by
  ext f
  simp only [mem_iUnion, mem_rigidFloerPairOfPantsSpace, mem_ofPred_eq]
  exact ⟨fun ⟨_, u, hu, h₀, _, hf⟩ ↦ ⟨u, hu, h₀, hf⟩, fun ⟨u, hu, h₀, hf⟩ ↦ ⟨_, u, hu, h₀, rfl, hf⟩⟩

/-- **The grading of the output of a rigid Floer pair of pants.** If the class `A` contains a rigid
Floer pair of pants, then `μ(x_∞, κ_∞) = 2 c₁(A) + μ(x_0, κ_0) + μ(x_1, κ_1) - n`, where `2n` is the
dimension of the manifold. -/
theorem hamiltonianGrading_eq_of_nonempty_rigidFloerPairOfPantsSpace
    (h : (rigidFloerPairOfPantsSpace hσ hc hHs K J κ A).Nonempty) :
    CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) ⟨x .inf, κ .inf⟩ =
      2 * PeriodGroup.chern _ _ A +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) ⟨x .zero, κ .zero⟩ +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .one) ⟨x .one, κ .one⟩ -
        (Module.finrank ℝ E / 2 : ℕ) := by
  rw [← rigidRecenteredFloerPairOfPantsSpace_zero hσ hc hHs K J κ A (by simp)] at h
  exact hamiltonianGrading_eq_of_nonempty_rigidRecenteredFloerPairOfPantsSpace h

/-- A class with a nonzero count contains a rigid Floer pair of pants. -/
theorem nonempty_rigidFloerPairOfPantsSpace_of_pairOfPantsCount_ne_zero
    (h : pairOfPantsCount hσ hc hHs K J κ A ≠ 0) :
    (rigidFloerPairOfPantsSpace hσ hc hHs K J κ A).Nonempty :=
  nonempty_of_ncard_ne_zero h

/-- If the first Chern number determines a class of the period group, for instance in a monotone
manifold, then two classes which both contain a rigid Floer pair of pants with the orbits `x_q` are
equal. -/
theorem eq_of_nonempty_rigidFloerPairOfPantsSpace {A' : SphericalPeriodGroup a c}
    (hinj : Injective (PeriodGroup.chern _ _ : SphericalPeriodGroup a c → ℤ))
    (h : (rigidFloerPairOfPantsSpace hσ hc hHs K J κ A).Nonempty)
    (h' : (rigidFloerPairOfPantsSpace hσ hc hHs K J κ A').Nonempty) : A = A' :=
  hinj <| by
    linarith [hamiltonianGrading_eq_of_nonempty_rigidFloerPairOfPantsSpace h,
      hamiltonianGrading_eq_of_nonempty_rigidFloerPairOfPantsSpace h']

/-- If the first Chern number determines a class of the period group, for instance in a monotone
manifold, then a nonzero count in one class is the number of all Floer pairs of pants of index `0`
with the orbits `x_q`. -/
theorem pairOfPantsCount_eq_ncard_of_ne_zero
    (hinj : Injective (PeriodGroup.chern _ _ : SphericalPeriodGroup a c → ℤ))
    (h : pairOfPantsCount hσ hc hHs K J κ A ≠ 0) :
    pairOfPantsCount hσ hc hHs K J κ A =
      {f : C(thricePuncturedSphereReal, M) | ∃ (u : ℝ × ℝ → M)
        (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
        hu.index hσ hc hHs κ = 0 ∧ ∀ z, f z = u z}.ncard := by
  rw [pairOfPantsCount_def, ← iUnion_rigidFloerPairOfPantsSpace]
  congr 1
  refine (subset_iUnion _ _).antisymm (iUnion_subset fun A' f hf ↦ ?_)
  rwa [eq_of_nonempty_rigidFloerPairOfPantsSpace hinj
    (nonempty_rigidFloerPairOfPantsSpace_of_pairOfPantsCount_ne_zero h) ⟨f, hf⟩]

section Recapping

variable [PathConnectedSpace M]

variable (hσ hc hHs K J κ A)

/-- **The recapping law of the rigid spaces.** The rigid Floer pairs of pants of class `A` relative
to the cap classes `B_q + κ_q` are those of class `A + B_0 + B_1 - B_∞` relative to the `κ_q`. -/
@[simp]
theorem rigidFloerPairOfPantsSpace_vadd (B : Puncture → SphericalPeriodGroup a c) :
    rigidFloerPairOfPantsSpace hσ hc hHs K J (fun q ↦ B q +ᵥ κ q) A =
      rigidFloerPairOfPantsSpace hσ hc hHs K J κ (A + B .zero + B .one - B .inf) := by
  simpa using rigidRecenteredFloerPairOfPantsSpace_vadd hσ hc hHs K J (c := 0) (by simp) κ A B

/-- **The recapping law of the counts.** The count in the class `A` relative to the cap classes
`B_q + κ_q` is the count in the class `A + B_0 + B_1 - B_∞` relative to the `κ_q`. -/
@[simp]
theorem pairOfPantsCount_vadd (B : Puncture → SphericalPeriodGroup a c) :
    pairOfPantsCount hσ hc hHs K J (fun q ↦ B q +ᵥ κ q) A =
      pairOfPantsCount hσ hc hHs K J κ (A + B .zero + B .one - B .inf) := by
  rw [pairOfPantsCount_def, pairOfPantsCount_def, rigidFloerPairOfPantsSpace_vadd]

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
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

/-- **Finitely many classes below every area level have a nonzero count.** Let `σ` be a symplectic
form on a closed manifold `M`, and `a` its integral on spherical classes. Let `K` and `J` be smooth
Floer data on the pair of pants, equal beyond the height `T₀` on every end `q` to `H_q(t) dt` and
`J_q(t)`, with `J` tamed by `σ` and nondegenerate one-periodic orbits of the `H_q`. Then for all
contractible orbits `x_q` with cap classes `κ_q` and every `L` only finitely many classes `A` of
area less than `L` have a nonzero count. The areas of the spherical classes may be dense in `ℝ`.
Only finitely many of these classes contain a Floer pair of pants at all, by
`TauCeti.SmoothTwoForm.finite_setOf_productClass_eq_and_area_lt`. -/
theorem finite_setOf_pairOfPantsCount_ne_zero_and_area_lt (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (κ : ∀ q, OrbitCapClass a c (x q)) (L : ℝ) :
    {A | pairOfPantsCount hσ hc hHs K J κ A ≠ 0 ∧ PeriodGroup.area _ _ A < L}.Finite := by
  refine (finite_setOf_productClass_eq_and_area_lt hK hKH hH hHs hJ hJe hnd hσ hJt ha κ L).subset
    fun A ⟨hA, hL⟩ ↦ ⟨?_, hL⟩
  obtain ⟨_, u, hu, -, huA, -⟩ :=
    nonempty_rigidFloerPairOfPantsSpace_of_pairOfPantsCount_ne_zero hA
  exact ⟨u, hu, huA⟩

end Finite

section Monotone

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ τ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

/-- **Finiteness of the rigid Floer pairs of pants in a monotone manifold.** Let `σ` be positively
spherically monotone, `σ = τ c₁` on spherical classes with `τ > 0`, let the one-periodic orbits of
the `H_q` be nondegenerate, and suppose that Floer pairs of pants and Floer trajectories have
nonnegative index and that trajectories of index `0` have equal ends, as for regular data. If the
Floer pairs of pants of index `0` with the orbits `x_q` are isolated, then in every class there are
finitely many, so `TauCeti.SmoothTwoForm.pairOfPantsCount` is their number. -/
theorem finite_rigidFloerPairOfPantsSpace (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hτ : 0 < τ) (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s)
    (hpants : ∀ ⦃y : ∀ q, contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (H q t)) 1⦄ ⦃v : ℝ × ℝ → M⦄
      (hv : IsFloerPairOfPants σ K J (fun q t ↦ (y q).val (q.endSign * t)) v)
      (κ : ∀ q, OrbitCapClass a c (y q)), 0 ≤ hv.index hσ hc hHs κ)
    (hind : ∀ q ⦃y₀ y₁ : contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1⦄ ⦃w : ℝ × ℝ → M⦄
      (hw : IsFloerTrajectory σ (positiveEndHamiltonian H q) (Jq q) y₀.val y₁.val w)
      (κ₀ : OrbitCapClass a c y₀) (κ₁ : OrbitCapClass a c y₁),
      0 ≤ hw.index hσ hc (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) κ₀ κ₁)
    (hind_eq : ∀ q ⦃y₀ y₁ : contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1⦄ ⦃w : ℝ × ℝ → M⦄
      (hw : IsFloerTrajectory σ (positiveEndHamiltonian H q) (Jq q) y₀.val y₁.val w)
      (κ₀ : OrbitCapClass a c y₀) (κ₁ : OrbitCapClass a c y₁),
      hw.index hσ hc (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) κ₀ κ₁ = 0 → y₀ = y₁)
    (κ : ∀ q, OrbitCapClass a c (x q))
    (hiso : IsDiscrete {f : C(thricePuncturedSphereReal, M) | ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
      hu.index hσ hc hHs κ = 0 ∧ ∀ z, f z = u z}) (A : SphericalPeriodGroup a c) :
    (rigidFloerPairOfPantsSpace hσ hc hHs K J κ A).Finite :=
  ((isCompact_setOf_isFloerPairOfPants_index_eq_zero hσ ha hc hK hKH hH hHs hJ hJt hJe hnd hτ hmon
    hpants hind hind_eq κ).finite hiso).subset
      ((subset_iUnion _ A).trans (iUnion_rigidFloerPairOfPantsSpace hσ hc hHs K J κ).subset)

end Monotone

end TauCeti.SmoothTwoForm
