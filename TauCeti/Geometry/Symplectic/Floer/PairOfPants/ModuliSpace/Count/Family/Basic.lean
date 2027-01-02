/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Index
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Index
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Support
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Monotone.Family.SmallIndex

/-!
# Counting the rigid solutions of a family of Floer pairs of pants

Let `(M, σ)` be a closed symplectic manifold and let `K_p`, `J_p` be Floer data on the pair of pants
`S = ℂ ∖ {0, 1}` that depend on a parameter `p` in a subset `C` of a finite-dimensional space `P`,
all with the same Hamiltonians `H_q` at the three ends. Let `x_q` be contractible one-periodic
orbits of the `H_q` with cap classes `κ_q`. The solutions of the family are the pairs `(p, u)` of a
parameter `p` and a Floer pair of pants `u` for the data at `p`. If the family is regular over an
open set of parameters, its solutions with parameters in that open set form a manifold of dimension
`ind(u) + dim P` near `(p, u)`, so the rigid solutions are those of index `-dim P`. The count takes
the rigid solutions with `p ∈ C`. Here `dim P` is `Module.finrank ℝ P`, which is the dimension of
`P` when `P` is finite-dimensional, the case meant here. This file sorts the rigid solutions over
`C` by the class `A` of `u` in the period group relative to the `κ_q`, and counts them class by
class.

If `P` is a point this is the count of `TauCeti.SmoothTwoForm.pairOfPantsCount`, which gives the
pair-of-pants product; that file derives the statements for one choice of data from those proved
here. If `P = ℝ` and `C = [0, 1]`, the family is a path between two choices of data, and the counts
are the coefficients of the candidate for a chain homotopy between their products. This is meant for
regular paths with finitely many rigid solutions. The homotopy equation is the subject of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Family.Homotopy`.

* If the class `A` contains a rigid solution, then
  `μ(x_∞, κ_∞) = 2 c₁(A) + μ(x_0, κ_0) + μ(x_1, κ_1) - n + dim P` for the gradings `μ`, where `2n`
  is the dimension of `M`.
* Recapping the orbits by classes `B_q` changes the class of a solution by `B_∞ - B_0 - B_1`, as
  for a single choice of data. So the count in the class `A` for the recapped orbits is the count in
  the class `A + B_0 + B_1 - B_∞` for the original caps.
* For a smooth tame family over a compact set `C`, with isolated orbits, only finitely many
  classes of area less than a given `L` have a nonzero count.
* If `M` is moreover positively spherically monotone, the orbits are nondegenerate and the family is
  smooth and tame over an open neighbourhood of `C`, there are finitely many rigid solutions,
  provided that they are isolated and that the solutions of the family and the Floer trajectories
  of the ends have the indices of regular data. These are hypotheses here.

The count is `Set.ncard`, which is `0` for an infinite set.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `rigidFloerPairOfPantsFamilySpace`: the rigid solutions of class `A` of a family.
* `pairOfPantsFamilyCount`: their number.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `hamiltonianGrading_eq_of_nonempty_rigidFloerPairOfPantsFamilySpace`: the grading of the output.
* `rigidFloerPairOfPantsFamilySpace_vadd` and `pairOfPantsFamilyCount_vadd`: the recapping laws.
* `pairOfPantsFamilyCount_union`: the count is additive in the parameter set, for finite sets of
  rigid solutions and if there is none over the overlap.
* `finite_setOf_pairOfPantsFamilyCount_ne_zero_and_area_lt`: finitely many classes with a nonzero
  count below every area level.
* `finite_rigidFloerPairOfPantsFamilySpace`: finiteness of the rigid solutions of a family in a
  monotone manifold.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the invariance of the operations under homotopies of the data.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  coefficients of operations over the Novikov ring.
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
  {H : Puncture → ℝ → M → ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (K : P → ℂ → M → ℂ →L[ℝ] ℝ)
  (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (C : Set P)
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  (κ : ∀ q, OrbitCapClass a c (x q)) (A : SphericalPeriodGroup a c)

/-- The **space of rigid solutions of class `A` of a family of data**: the pairs `(p, u)` of a
parameter `p ∈ C` and a map `u : S → M` which is a Floer pair of pants for the data `K_p`, `J_p`, of
index `-dim P`, with contractible orbits `x_q`, and of class `A` relative to the cap classes `κ_q`
of the orbits. The space `P` of parameters is meant to be finite-dimensional. -/
def rigidFloerPairOfPantsFamilySpace : Set (P × C(thricePuncturedSphereReal, M)) :=
  {r | r.1 ∈ C ∧ ∃ (u : ℝ × ℝ → M)
    (hu : IsFloerPairOfPants σ (K r.1) (J r.1) (fun q t ↦ (x q).val (q.endSign * t)) u),
    hu.index hσ hc hHs κ + Module.finrank ℝ P = 0 ∧ hu.productClass κ = A ∧ ∀ z, r.2 z = u z}

/-- The **number of rigid solutions of class `A` of a family of data** over the parameter set `C`,
with contractible orbits `x_q`, relative to the cap classes `κ_q` of the orbits. It is `0` if there
are infinitely many. -/
noncomputable def pairOfPantsFamilyCount : ℕ :=
  (rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ A).ncard

/-- The defining equation of `TauCeti.SmoothTwoForm.pairOfPantsFamilyCount`. -/
theorem pairOfPantsFamilyCount_def : pairOfPantsFamilyCount hσ hc hHs K J C κ A =
    (rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ A).ncard :=
  (rfl)

variable {hσ hc hHs K J C κ A}

@[simp]
theorem mem_rigidFloerPairOfPantsFamilySpace {r : P × C(thricePuncturedSphereReal, M)} :
    r ∈ rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ A ↔ r.1 ∈ C ∧ ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPairOfPants σ (K r.1) (J r.1) (fun q t ↦ (x q).val (q.endSign * t)) u),
      hu.index hσ hc hHs κ + Module.finrank ℝ P = 0 ∧ hu.productClass κ = A ∧ ∀ z, r.2 z = u z :=
  Iff.rfl

/-- The pair of a parameter `p` and the restriction to `S` of a Floer pair of pants `u` for the data
at `p` is a rigid solution of class `A` exactly when `p ∈ C` and `u` has index `-dim P` and
class `A`. -/
theorem mem_rigidFloerPairOfPantsFamilySpace_iff_of_forall_apply_eq
    {r : P × C(thricePuncturedSphereReal, M)} {u : ℝ × ℝ → M} (h : ∀ z, r.2 z = u z)
    (hu : IsFloerPairOfPants σ (K r.1) (J r.1) (fun q t ↦ (x q).val (q.endSign * t)) u) :
    r ∈ rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ A ↔
      r.1 ∈ C ∧ hu.index hσ hc hHs κ + Module.finrank ℝ P = 0 ∧ hu.productClass κ = A := by
  refine and_congr_right fun _ ↦ ⟨fun ⟨v, hv, hv₀, hvA, hrv⟩ ↦ ?_,
    fun ⟨h₀, hA⟩ ↦ ⟨u, hu, h₀, hA, h⟩⟩
  have huv : EqOn u v thricePuncturedSphereReal := fun z hz ↦ (h ⟨z, hz⟩).symm.trans (hrv ⟨z, hz⟩)
  exact ⟨by rwa [hu.index_congr hσ hc hHs hv huv κ], (hu.productClass_congr hv huv κ).trans hvA⟩

variable (hσ hc hHs K J C κ) in
/-- The spaces of rigid solutions of a family of different classes are disjoint. -/
theorem pairwise_disjoint_rigidFloerPairOfPantsFamilySpace :
    Pairwise (Disjoint on rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ) := by
  refine fun A A' hA ↦ disjoint_left.2 fun r ⟨_, u, hu, _, huA, hr⟩ hr' ↦ hA ?_
  exact huA.symm.trans
    ((mem_rigidFloerPairOfPantsFamilySpace_iff_of_forall_apply_eq hr hu).1 hr').2.2

variable (hσ hc hHs K J C κ) in
/-- The spaces of rigid solutions of the different classes make up the set of all solutions of the
family of index `-dim P`. -/
theorem iUnion_rigidFloerPairOfPantsFamilySpace :
    ⋃ A, rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ A =
      {r : P × C(thricePuncturedSphereReal, M) | r.1 ∈ C ∧ ∃ (u : ℝ × ℝ → M)
        (hu : IsFloerPairOfPants σ (K r.1) (J r.1) (fun q t ↦ (x q).val (q.endSign * t)) u),
        hu.index hσ hc hHs κ + Module.finrank ℝ P = 0 ∧ ∀ z, r.2 z = u z} := by
  ext r
  simp only [mem_iUnion, mem_rigidFloerPairOfPantsFamilySpace, mem_ofPred_eq]
  exact ⟨fun ⟨_, hr, u, hu, h₀, _, h⟩ ↦ ⟨hr, u, hu, h₀, h⟩,
    fun ⟨hr, u, hu, h₀, h⟩ ↦ ⟨_, hr, u, hu, h₀, rfl, h⟩⟩

/-- **The grading of the output of a rigid solution of a family.** If the class `A` contains a rigid
solution, then `μ(x_∞, κ_∞) = 2 c₁(A) + μ(x_0, κ_0) + μ(x_1, κ_1) - n + dim P`, where `2n` is the
dimension of the manifold. -/
theorem hamiltonianGrading_eq_of_nonempty_rigidFloerPairOfPantsFamilySpace
    (h : (rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ A).Nonempty) :
    CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) ⟨x .inf, κ .inf⟩ =
      2 * PeriodGroup.chern _ _ A +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) ⟨x .zero, κ .zero⟩ +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .one) ⟨x .one, κ .one⟩ -
        (Module.finrank ℝ E / 2 : ℕ) + Module.finrank ℝ P := by
  obtain ⟨_, _, u, hu, h₀, rfl, -⟩ := h
  rw [IsFloerPairOfPants.index_def] at h₀
  linarith

/-- A class with a nonzero count contains a rigid solution of the family. -/
theorem nonempty_rigidFloerPairOfPantsFamilySpace_of_pairOfPantsFamilyCount_ne_zero
    (h : pairOfPantsFamilyCount hσ hc hHs K J C κ A ≠ 0) :
    (rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ A).Nonempty :=
  nonempty_of_ncard_ne_zero h

section Parameters

/-! ### Dependence on the parameter set -/

/-- The rigid solutions over a smaller set of parameters are rigid solutions. -/
theorem rigidFloerPairOfPantsFamilySpace_mono {C' : Set P} (h : C ⊆ C') :
    rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ A ⊆
      rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C' κ A :=
  fun _ hr ↦ ⟨h hr.1, hr.2⟩

variable (hσ hc hHs K J κ A)

/-- The rigid solutions over a union of parameter sets. -/
theorem rigidFloerPairOfPantsFamilySpace_union (C C' : Set P) :
    rigidFloerPairOfPantsFamilySpace hσ hc hHs K J (C ∪ C') κ A =
      rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ A ∪
        rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C' κ A :=
  ext fun _ ↦ or_and_right

/-- There are no solutions over the empty set of parameters. -/
@[simp]
theorem rigidFloerPairOfPantsFamilySpace_empty :
    rigidFloerPairOfPantsFamilySpace hσ hc hHs K J ∅ κ A = ∅ :=
  eq_empty_of_forall_notMem fun _ hr ↦ hr.1

/-- The count over the empty set of parameters is zero. -/
@[simp]
theorem pairOfPantsFamilyCount_empty : pairOfPantsFamilyCount hσ hc hHs K J ∅ κ A = 0 := by
  rw [pairOfPantsFamilyCount_def, rigidFloerPairOfPantsFamilySpace_empty, ncard_empty]

variable {hσ hc hHs K J κ A} in
/-- **The count of rigid solutions is additive in the parameter set**, if there are finitely many
rigid solutions over each of the two parameter sets. The parameter sets may overlap, as two
consecutive intervals do, if there is no rigid solution over the overlap. -/
theorem pairOfPantsFamilyCount_union {C C' : Set P}
    (hd : rigidFloerPairOfPantsFamilySpace hσ hc hHs K J (C ∩ C') κ A = ∅)
    (hC : (rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ A).Finite)
    (hC' : (rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C' κ A).Finite) :
    pairOfPantsFamilyCount hσ hc hHs K J (C ∪ C') κ A =
      pairOfPantsFamilyCount hσ hc hHs K J C κ A + pairOfPantsFamilyCount hσ hc hHs K J C' κ A := by
  rw [pairOfPantsFamilyCount_def, rigidFloerPairOfPantsFamilySpace_union,
    ncard_union_eq _ hC hC', pairOfPantsFamilyCount_def, pairOfPantsFamilyCount_def]
  exact disjoint_left.2 fun r hr hr' ↦
    eq_empty_iff_forall_notMem.1 hd r ⟨⟨hr.1, hr'.1⟩, hr.2⟩

end Parameters

section Recapping

variable [PathConnectedSpace M]

variable (hσ hc hHs K J C κ A)

/-- **The recapping law of the rigid spaces of a family.** The rigid solutions of class `A` relative
to the cap classes `B_q + κ_q` are those of class `A + B_0 + B_1 - B_∞` relative to the `κ_q`. -/
@[simp]
theorem rigidFloerPairOfPantsFamilySpace_vadd (B : Puncture → SphericalPeriodGroup a c) :
    rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C (fun q ↦ B q +ᵥ κ q) A =
      rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ (A + B .zero + B .one - B .inf) := by
  ext r
  simp only [mem_rigidFloerPairOfPantsFamilySpace]
  refine and_congr_right fun _ ↦ exists₂_congr fun u hu ↦ ?_
  rw [hu.index_eq_index hσ hc hHs _ κ, hu.productClass_vadd]
  exact and_congr_right' <| and_congr_left' ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩

/-- **The recapping law of the counts of a family.** The count in the class `A` relative to the cap
classes `B_q + κ_q` is the count in the class `A + B_0 + B_1 - B_∞` relative to the `κ_q`. -/
@[simp]
theorem pairOfPantsFamilyCount_vadd (B : Puncture → SphericalPeriodGroup a c) :
    pairOfPantsFamilyCount hσ hc hHs K J C (fun q ↦ B q +ᵥ κ q) A =
      pairOfPantsFamilyCount hσ hc hHs K J C κ (A + B .zero + B .one - B .inf) := by
  rw [pairOfPantsFamilyCount_def, pairOfPantsFamilyCount_def,
    rigidFloerPairOfPantsFamilySpace_vadd]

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
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {O C : Set P}
  {K : P → ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

/-- **Finitely many classes below every area level have a nonzero count, for a compact family.** Let
`σ` be a symplectic form on a closed manifold `M`, and `a` its integral on spherical classes. Let
`K_p` be perturbations on the pair of pants which are smooth in the parameter `p` of an open set
`O`. Over a compact set `C ⊆ O` let the `J_p` be smooth jointly in the parameter and tamed by `σ`,
and let the data `K_p`, `J_p` be equal beyond the height `T₀` on every end `q` to `H_q(t) dt` and
`J_q(t)`, with isolated one-periodic orbits of the `H_q`, which holds if they are nondegenerate.
Then for all contractible orbits `x_q` with cap classes `κ_q` and every `L` only finitely many
classes `A` of area less than `L` have a nonzero count of rigid solutions over `C`. -/
theorem finite_setOf_pairOfPantsFamilyCount_ne_zero_and_area_lt (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
    (hK : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x))
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
      ((C ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J p z x))
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (hiso : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ z in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
        y' 0 = z → y' = y)
    (κ : ∀ q, OrbitCapClass a c (x q)) (L : ℝ) :
    {A | pairOfPantsFamilyCount hσ hc hHs K J C κ A ≠ 0 ∧ PeriodGroup.area _ _ A < L}.Finite := by
  refine (finite_setOf_exists_productClass_eq_and_area_lt_of_isCompact hC hKH hH hHs hJ hJe hiso
    hσ hO hCO hK hJt ha κ L).subset fun A ⟨hA, hL⟩ ↦ ⟨?_, hL⟩
  obtain ⟨r, hr, u, hu, -, huA, -⟩ :=
    nonempty_rigidFloerPairOfPantsFamilySpace_of_pairOfPantsFamilyCount_ne_zero hA
  exact ⟨r.1, hr, u, hu, huA⟩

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
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {O C : Set P}
  {K : P → ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ τ : ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

/-- **Finiteness of the rigid solutions of a family in a monotone manifold.** Let `σ` be positively
spherically monotone, `σ = τ c₁` on spherical classes with `τ > 0`, let the one-periodic orbits of
the `H_q` be nondegenerate, and let `P` be a space of finite dimension. Let `K_p` and `J_p` be
smooth in the parameter and `J_p` be tamed by `σ` over an open set `O ⊆ P`, and let `C ⊆ O` be
compact, such that for `p ∈ C` the data are `H_q(t) dt` and `J_q(t)` beyond a common height on the
ends. Suppose that the Floer pairs of pants for the data at `p ∈ C` have index at least `-dim P`,
that Floer trajectories of the ends have nonnegative index and that trajectories of index `0` have
equal ends, as for a regular family. If the solutions `(p, u)` of index `-dim P` with
the orbits `x_q` are isolated, then in every class there are finitely many, so
`TauCeti.SmoothTwoForm.pairOfPantsFamilyCount` is their number. -/
theorem finite_rigidFloerPairOfPantsFamilySpace (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
    (hK : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x))
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J p z x))
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hτ : 0 < τ) (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s)
    (hpants : ∀ p ∈ C, ∀ ⦃y : ∀ q, contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (H q t)) 1⦄ ⦃v : ℝ × ℝ → M⦄
      (hv : IsFloerPairOfPants σ (K p) (J p) (fun q t ↦ (y q).val (q.endSign * t)) v)
      (κ : ∀ q, OrbitCapClass a c (y q)), 0 ≤ hv.index hσ hc hHs κ + Module.finrank ℝ P)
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
    (hiso : IsDiscrete {r : P × C(thricePuncturedSphereReal, M) | r.1 ∈ C ∧ ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPairOfPants σ (K r.1) (J r.1) (fun q t ↦ (x q).val (q.endSign * t)) u),
      hu.index hσ hc hHs κ + Module.finrank ℝ P = 0 ∧ ∀ z, r.2 z = u z})
    (A : SphericalPeriodGroup a c) :
    (rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ A).Finite :=
  ((isCompact_setOf_isFloerPairOfPants_family_index_add_eq_zero hσ ha hc hH hHs hnd hτ hmon hO hC
    hCO hK hKH hJ hJt hJe hpants hind hind_eq κ).finite hiso).subset
      ((subset_iUnion _ A).trans (iUnion_rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ).subset)

end Monotone

end TauCeti.SmoothTwoForm
