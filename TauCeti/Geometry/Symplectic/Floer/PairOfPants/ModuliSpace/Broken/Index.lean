/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Broken
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VirtualDimension
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace.Index
import TauCeti.Algebra.BigOperators.Fin

/-!
# The index of a broken Floer pair of pants

Let `(M, σ)` be a closed symplectic manifold and `c` the first Chern number on its spherical
classes. The *index* of a broken Floer pair of pants `b`
(`TauCeti.SmoothTwoForm.FloerBrokenPairOfPants`) is the sum of the virtual dimension of its core and
of the indices of its levels. We compare it with the virtual dimension of Floer pairs of pants `u`
with the same asymptotic orbits `x_q`, for instance those of a sequence converging to `b`, and
deduce when nothing breaks off in the limit.

**Index and virtual dimension.** For every such `u` there is a class `B` in the spherical period
group with

`vd(u) = ind(b) + 2 c(B)`

(`FloerBrokenPairOfPants.exists_virtualDimension_eq_index_add`), because the gradings of the
intermediate orbits cancel along each chain of levels. At the output end the levels are trajectories
of the time-reversed Hamiltonian, whose gradings have the opposite sign, and the output also enters
the virtual dimension with the opposite sign. So `vd(u) - ind(b)` is a multiple of `2 N`, where `N`
is the minimal Chern number of `M`. In the geometric picture `B` is the class of the spheres which
bubble off.

**Exclusion of breaking.** Suppose that Floer pairs of pants with contractible orbits have virtual
dimension at least zero, and that Floer trajectories of the end Hamiltonians between contractible
orbits which depend on `s` have index at least one. Both hold when the linearized operators are
surjective: the index is then the dimension of the kernel, which for a trajectory `v` depending on
`s` contains `∂ₛv ≠ 0`. Then the index of `b` is at least the number of its levels depending on `s`,
and if it is zero, the core has the asymptotic orbits `x_q` and virtual dimension zero.

**Targets on which `c` vanishes.** If `c` vanishes on spherical classes, then `vd(u) = ind(b)`, so
at most `vd(u)` trajectories depending on `s` break off. In virtual dimension zero none does: a
sequence of Floer pairs of pants of virtual dimension zero and bounded energy has a subsequence
which converges to such a Floer pair of pants off finitely many points, at which energy concentrates
(`exists_subseq_tendsto_of_virtualDimension_eq_zero`). The index does not exclude these points,
since all spheres have Chern number zero. The bound of the energy is a hypothesis, since here the
virtual dimension does not bound the energy.

The module `TauCeti.Geometry.Symplectic.Floer.SphereTree` computes the expected dimensions of the
strata of limits with sphere trees. Here the index is computed for the limits themselves.

## Main definitions

* `TauCeti.SmoothTwoForm.FloerBrokenPairOfPants.index`: the index of a broken Floer pair of pants.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `FloerBrokenPairOfPants.exists_virtualDimension_eq_index_add`: the virtual dimension and the index
  differ by twice a Chern number.
* `FloerBrokenPairOfPants.two_mul_minChernNumber_dvd_virtualDimension_sub_index`: they are congruent
  modulo twice the minimal Chern number.
* `FloerBrokenPairOfPants.sum_card_filter_level_le_index`: the index bounds the number of levels
  depending on `s`.
* `FloerBrokenPairOfPants.orbit_eq_and_virtualDimension_eq_zero_of_index_eq_zero`: exclusion of
  breaking in index zero.
* `exists_subseq_tendsto_of_virtualDimension_eq_zero`: limits in virtual dimension zero if `c`
  vanishes on spherical classes.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524, on targets on which the first Chern class vanishes.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the index of broken trajectories.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Chapter 12, on the
  pair-of-pants product.
-/

public section

noncomputable section

open Function Set Filter MeasureTheory CategoryTheory AlgebraicTopology HomotopyGroup
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture Complex
open scoped Topology Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M]
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {σ : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

namespace FloerBrokenPairOfPants

variable (b : FloerBrokenPairOfPants σ K J H Jq x) (hσ : σ.IsSymplectic)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)

variable (ω) in
/-- The **index** of a broken Floer pair of pants in a closed symplectic manifold: the virtual
dimension of its core plus the indices of its levels. -/
def index : ℤ :=
  b.isFloerPairOfPants.virtualDimension ω hσ hHs hc + ∑ q, ∑ i,
    (b.isFloerTrajectory q i).index ω hσ (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) hc

/-- The index of a broken Floer pair of pants is the virtual dimension of its core plus the indices
of its levels. -/
theorem index_def : b.index ω hσ hHs hc =
    b.isFloerPairOfPants.virtualDimension ω hσ hHs hc + ∑ q, ∑ i,
      (b.isFloerTrajectory q i).index ω hσ (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) hc :=
  (rfl)

variable (hH : ∀ q, Periodic (H q) 1)
  (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))

include hH hnd in
/-- Along the chain of an end the indices add up to the signed difference of the gradings of its
orbits, up to twice a Chern number. -/
private theorem exists_sum_index_eq (q : Puncture) (κ : OrbitCapClass ω c (b.orbit q))
    (κ' : OrbitCapClass ω c (x q)) :
    ∃ B : SphericalPeriodGroup ω c, ((∑ i, (b.isFloerTrajectory q i).index ω hσ
        (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) hc : ℤ) : ℝ) =
      q.endSign * (hσ.orbitGrading (hHs q) hc ⟨x q, κ'⟩ -
        hσ.orbitGrading (hHs q) hc ⟨b.orbit q, κ⟩) + 2 * PeriodGroup.chern _ _ B := by
  have hGs := contMDiff_uncurry_positiveEndHamiltonian (hHs q)
  let κn : ∀ j, OrbitCapClass ω c (b.node q j) := fun _ ↦ Classical.arbitrary _
  obtain ⟨κ₁, h₁⟩ := hσ.exists_orbitGrading_positiveEndHamiltonian_eq hc (hH q) (hHs q)
    (b.node_last q) (hnd q _ (contractiblePeriodicSolutions_subset (x q).property)) κ'
  obtain ⟨κ₀, h₀⟩ := hσ.exists_orbitGrading_positiveEndHamiltonian_eq hc (hH q) (hHs q)
    (b.node_zero q) (hnd q _ (contractiblePeriodicSolutions_subset (b.orbit q).property)) κ
  have hκ₁ := congrArg (Int.cast (R := ℝ))
    (hσ.orbitGrading_sub_orbitGrading hGs hc (κn (Fin.last _)) κ₁)
  have hκ₀ := congrArg (Int.cast (R := ℝ)) (hσ.orbitGrading_sub_orbitGrading hGs hc (κn 0) κ₀)
  have hsum := Fin.sum_univ_succ_sub_castSucc fun j ↦ hσ.orbitGrading hGs hc ⟨b.node q j, κn j⟩
  refine ⟨(κn (Fin.last _) -ᵥ κ₁) - (κn 0 -ᵥ κ₀) +
    ∑ i, (κn i.castSucc -ᵥ (b.isFloerTrajectory q i).transport (κn i.succ)), ?_⟩
  simp only [fun i ↦ (b.isFloerTrajectory q i).index_eq hσ hGs hc (κn i.castSucc) (κn i.succ),
    Finset.sum_add_distrib, hsum, ← Finset.mul_sum, map_add, map_sub, map_sum]
  push_cast at hκ₁ hκ₀ ⊢
  linear_combination hκ₁ - hκ₀ + h₁ - h₀

include hH hnd in
/-- **Additivity of the index up to Chern numbers of spheres.** If the orbits of the `H_q` are
nondegenerate, the virtual dimension of every Floer pair of pants with asymptotic orbits `x_q` is
the index of every broken Floer pair of pants with these orbits, plus twice the first Chern number
of a class in the spherical period group. -/
theorem exists_virtualDimension_eq_index_add {u : ℝ × ℝ → M}
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) :
    ∃ B : SphericalPeriodGroup ω c,
      hu.virtualDimension ω hσ hHs hc = b.index ω hσ hHs hc + 2 * PeriodGroup.chern _ _ B := by
  let κ : ∀ q, OrbitCapClass ω c (b.orbit q) := fun _ ↦ Classical.arbitrary _
  let κ' : ∀ q, OrbitCapClass ω c (x q) := fun _ ↦ Classical.arbitrary _
  choose B hB using fun q ↦ b.exists_sum_index_eq hσ hHs hc hH hnd q (κ q) (κ' q)
  refine ⟨(κ' .inf -ᵥ hu.glue (κ' .zero) (κ' .one)) -
    (κ .inf -ᵥ b.isFloerPairOfPants.glue (κ .zero) (κ .one)) - B .zero - B .one - B .inf, ?_⟩
  have h₀ := hB .zero
  have h₁ := hB .one
  have h₂ := hB .inf
  rw [endSign_zero] at h₀
  rw [endSign_one] at h₁
  rw [endSign_inf] at h₂
  rw [index_def, Puncture.sum_univ, hu.virtualDimension_eq hσ hHs hc κ',
    b.isFloerPairOfPants.virtualDimension_eq hσ hHs hc κ, map_sub, map_sub, map_sub, map_sub,
    ← Int.cast_inj (α := ℝ)]
  push_cast at h₀ h₁ h₂ ⊢
  linear_combination -h₀ - h₁ - h₂

include hH hnd in
/-- The virtual dimension of a Floer pair of pants and the index of a broken Floer pair of pants
with the same nondegenerate asymptotic orbits are congruent modulo twice the minimal Chern
number. -/
theorem two_mul_minChernNumber_dvd_virtualDimension_sub_index {u : ℝ × ℝ → M}
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) :
    ((2 * PeriodGroup.minChernNumber (ω.comp (sphericalClasses M 1).subtype)
      (c.comp (sphericalClasses M 1).subtype) : ℕ) : ℤ) ∣
      hu.virtualDimension ω hσ hHs hc - b.index ω hσ hHs hc := by
  obtain ⟨B, hB⟩ := b.exists_virtualDimension_eq_index_add hσ hHs hc hH hnd hu
  rw [hB, add_sub_cancel_left, ← PeriodGroup.degree_apply]
  exact PeriodGroup.two_mul_minChernNumber_dvd_degree _ _ B

include hH hnd in
/-- **Additivity of the index if `c` vanishes on spherical classes.** Then the index of a broken
Floer pair of pants is the virtual dimension of every Floer pair of pants with the same
nondegenerate asymptotic orbits. -/
theorem virtualDimension_eq_index_of_chern_eq_zero
    (hc₀ : ∀ s, c.comp (sphericalClasses M 1).subtype s = 0) {u : ℝ × ℝ → M}
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) :
    hu.virtualDimension ω hσ hHs hc = b.index ω hσ hHs hc := by
  obtain ⟨B, hB⟩ := b.exists_virtualDimension_eq_index_add hσ hHs hc hH hnd hu
  rw [hB, PeriodGroup.chern_eq_zero hc₀ B, mul_zero, add_zero]

/-! ### Exclusion of breaking -/

variable (hreg : ∀ (y : ∀ q, contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (H q t)) 1) (v : ℝ × ℝ → M)
    (hv : IsFloerPairOfPants σ K J (fun q t ↦ (y q).val (q.endSign * t)) v),
    0 ≤ hv.virtualDimension ω hσ hHs hc)
  (hreg' : ∀ (q : Puncture) (y₀ y₁ : contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) (v : ℝ × ℝ → M)
    (hv : IsFloerTrajectory σ (positiveEndHamiltonian H q) (Jq q) y₀.val y₁.val v),
    (∃ s t, v (s, t) ≠ v (0, t)) →
      1 ≤ hv.index ω hσ (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) hc)

open Classical in
include hreg hreg' in
/-- The number of levels depending on `s` of a broken Floer pair of pants is at most its index, if
Floer pairs of pants have virtual dimension at least zero and Floer trajectories depending on `s`
have index at least one. -/
theorem sum_card_filter_level_le_index (b : FloerBrokenPairOfPants σ K J H Jq x) :
    (∑ q, ({i | ∃ s t, b.level q i (s, t) ≠ b.level q i (0, t)} : Finset _).card : ℕ) ≤
      b.index ω hσ hHs hc := by
  rw [index_def]
  refine le_add_of_nonneg_of_le (hreg _ _ _) ?_
  push_cast [Finset.card_filter]
  refine Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · exact hreg' q _ _ _ _ hi
  · push Not at hi
    exact ((b.isFloerTrajectory q i).index_eq_zero_of_forall_apply_eq hσ _ hc hi).ge

include hreg hreg' in
/-- **Exclusion of breaking.** Suppose that Floer pairs of pants have virtual dimension at least
zero and that Floer trajectories of the end Hamiltonians depending on `s` have index at least one.
Then the core of a broken Floer pair of pants of index zero with asymptotic orbits `x_q` is a Floer
pair of pants with asymptotic orbits `x_q`, of virtual dimension zero. -/
theorem orbit_eq_and_virtualDimension_eq_zero_of_index_eq_zero
    (b : FloerBrokenPairOfPants σ K J H Jq x) (hb : b.index ω hσ hHs hc = 0) :
    b.orbit = x ∧ ∃ hv : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) b.core,
      hv.virtualDimension ω hσ hHs hc = 0 := by
  classical
  have h₁ := sum_card_filter_level_le_index hσ hHs hc hreg hreg' b
  have hst (q i s t) : b.level q i (s, t) = b.level q i (0, t) := by
    by_contra hne
    have : 0 < ∑ q, ({i | ∃ s t, b.level q i (s, t) ≠ b.level q i (0, t)} : Finset _).card :=
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨q, Finset.mem_univ q,
        Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, s, t, hne⟩⟩⟩
    lia
  have hnode (q) (j : Fin (b.length q + 1)) : b.node q j = b.node q 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ i hi =>
      rw [← hi]
      exact (Subtype.ext ((b.isFloerTrajectory q i).eq_of_forall_apply_eq (hst q i)).1).symm
  have hx : b.orbit = x := funext fun q ↦ Subtype.ext <| funext fun t ↦ by
    have h₀ := b.node_zero q (q.endSign * t)
    rw [← hnode q (Fin.last _), b.node_last q] at h₀
    simpa only [endSign_mul_endSign_mul] using h₀.symm
  rw [index_def] at hb
  simp only [fun q i ↦ (b.isFloerTrajectory q i).index_eq_zero_of_forall_apply_eq (ω := ω) hσ
    (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) hc (hst q i), Finset.sum_const_zero,
    add_zero] at hb
  have hcore (y) (hy : b.orbit = y) :
      ∃ hv : IsFloerPairOfPants σ K J (fun q t ↦ (y q).val (q.endSign * t)) b.core,
        hv.virtualDimension ω hσ hHs hc = 0 := by
    subst hy
    exact ⟨b.isFloerPairOfPants, hb⟩
  exact ⟨hx, hcore x hx⟩

end FloerBrokenPairOfPants

/-! ### Limits if `c` vanishes on spherical classes -/

variable (hσ : σ.IsSymplectic)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)
  (hH : ∀ q, Periodic (H q) 1)
  (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w y = H q (q.endCoord w).im y • q.endAngularForm w)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJ₀ : ∀ z ∈ thricePuncturedSphereReal,
    ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
  (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
  (hreg : ∀ (y : ∀ q, contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (H q t)) 1) (v : ℝ × ℝ → M)
    (hv : IsFloerPairOfPants σ K J (fun q t ↦ (y q).val (q.endSign * t)) v),
    0 ≤ hv.virtualDimension ω hσ hHs hc)
  (hreg' : ∀ (q : Puncture) (y₀ y₁ : contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) (v : ℝ × ℝ → M)
    (hv : IsFloerTrajectory σ (positiveEndHamiltonian H q) (Jq q) y₀.val y₁.val v),
    (∃ s t, v (s, t) ≠ v (0, t)) →
      1 ≤ hv.index ω hσ (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) hc)

include hK hKH hH hHs hJ hJt hJ₀ hJe hnd hreg hreg' in
/-- **Limits in virtual dimension zero.** Let `c` vanish on spherical classes, let the one-periodic
orbits be nondegenerate, and suppose that Floer pairs of pants have virtual dimension at least zero
and that Floer trajectories of the end Hamiltonians depending on `s` have index at least one, as is
the case for regular data. Then every sequence of Floer pairs of pants of virtual dimension zero and
bounded energy with fixed contractible asymptotic orbits `x_q` has a subsequence which converges to
a Floer pair of pants `v` of virtual dimension zero with the same orbits. The convergence is locally
uniform off a finite set of points, at each of which a positive amount `m` of energy
concentrates. -/
theorem exists_subseq_tendsto_of_virtualDimension_eq_zero
    (hc₀ : ∀ s, c.comp (sphericalClasses M 1).subtype s = 0) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) (u k))
    (hd : ∀ k, (hu k).virtualDimension ω hσ hHs hc = 0) {A : ℝ}
    (hA : ∀ k, ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (v : ℝ × ℝ → M)
      (hv : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) v),
      hv.virtualDimension ω hσ hHs hc = 0 ∧
        ∃ Z : Finset (ℝ × ℝ), (Z : Set (ℝ × ℝ)) ⊆ thricePuncturedSphereReal ∧
          (∀ z ∈ thricePuncturedSphereReal \ ↑Z,
            Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
          ∀ z ∈ Z, ∃ m > 0, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in Metric.ball z ε,
              σ.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
                (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
            (𝓝 (m + ∫ y in Metric.ball z ε,
              σ.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
                (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y)) := by
  obtain ⟨φ, hφ, b, Z, m, ρ, Zq, μ, h⟩ := exists_floerBrokenPairOfPants_isLimit
    hσ.isNondegenerate hK hKH hH hHs hJ hJt hJ₀ hJe hnd hu hA
  obtain ⟨-, hv, hv₀⟩ := b.orbit_eq_and_virtualDimension_eq_zero_of_index_eq_zero hσ hHs hc hreg
    hreg' <| (b.virtualDimension_eq_index_of_chern_eq_zero hσ hHs hc hH hnd hc₀ (hu 0)).symm.trans
      (hd 0)
  exact ⟨φ, hφ, b.core, hv, hv₀, Z, h.subset, h.tendsto,
    fun z hz ↦ ⟨m z, h.mass_pos z hz, h.tendsto_setIntegral_ball z hz⟩⟩

end TauCeti.SmoothTwoForm
