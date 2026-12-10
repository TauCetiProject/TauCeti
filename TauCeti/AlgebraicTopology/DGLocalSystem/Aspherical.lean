/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra
public import TauCeti.Algebra.Homology.DG.Module.Right.Homology
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.QuasiIso
import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Aspherical

/-!
# The loop chain algebra of an aspherical space

For a pointed space `(B, b)`, the degree-zero truncation
`C_*(Ω_b B; R) → R[π₁(B, b)]` (`TauCeti.loopChainToGroupAlgebraDGAlgHom`) is a morphism of
differential graded algebras to the group ring with the zero differential. On cohomology it is a
left inverse of the inclusion `R[π₁(B, b)] → H(C_*(Ω_b B; R))` of zeroth homology
(`TauCeti.groupAlgebraToLoopChainCohomology`), which is therefore injective for every space.

When `B` is aspherical at `b`, that is, `π_(n + 2)(B, b)` vanishes for every `n`, each path
component of the Moore loop space is weakly contractible, so the cubical homology of `Ω_b B`
vanishes in positive degrees
(`TauCeti.MooreLoopSpace.isZero_homology_normalizedCubicalChainComplex_of_forall_subsingleton`).
Then the cohomology of `C_*(Ω_b B; R)` is the group ring, concentrated in degree zero
(`TauCeti.groupAlgebraLoopChainCohomologyAlgEquiv`), and the degree-zero truncation is a
quasi-isomorphism of differential graded algebras
(`TauCeti.bijective_cohomologyMap_loopChainToGroupAlgebraDGAlgHom`). So over an aspherical space,
the chain algebra over which DG local systems are modules is quasi-isomorphic to the group ring
of the fundamental group, over which classical local systems are modules. Path-connectedness of
`B` is not needed.

The same holds for `C_*(Ω_b B; R)` as a right module over itself
(`TauCeti.IsDGAlgebra.isDGRightModule`), the coefficients of the twisted complexes whose homology
is that of the based path space. The degree-zero truncation induces an `R`-linear map
`H(C_*(Ω_b B; R)) → R[π₁(B, b)]` on its cohomology
(`TauCeti.loopChainRightCohomologyToGroupAlgebra`), which is bijective when `B` is aspherical
(`TauCeti.loopChainRightCohomologyToGroupAlgebra_bijective`). Read degree by degree, this
cohomology vanishes outside degree zero (`TauCeti.cohomologyGrading_loopChainRight_eq_bot`) and is
the group ring in degree zero (`TauCeti.loopChainRightCohomologyGradingZeroEquiv`).

Over an aspherical space a cycle of the loop chain algebra whose truncation vanishes bounds a
chain with any prescribed truncation
(`TauCeti.exists_cubicalChainDifferential_eq_and_loopChainToGroupAlgebra_eq`): the truncation is a
quasi-isomorphism, read on relative cycles. Since twisted complexes of semi-free cocycles preserve
quasi-isomorphisms of DG algebras, a cycle of the twisted complex of a twisting cocycle over
`C_*(Ω_b B; R)` is a boundary as soon as its truncation is a boundary of the twisted complex over
`R[π₁(B, b)]` of the truncated cocycle (in the namespace `TauCeti.TwistingCocycle`,
`exists_twistedDifferential_eq_of_map_loopChainToGroupAlgebraDGAlgHom`).

## Main results

* `TauCeti.groupAlgebraToLoopChainCohomology_surjective`: for an aspherical space the inclusion
  of zeroth homology is surjective.
* `TauCeti.groupAlgebraLoopChainCohomologyAlgEquiv`: for an aspherical space,
  `R[π₁(B, b)] ≃ₐ[R] H(C_*(Ω_b B; R))`, whose inverse is the degree-zero truncation on cohomology
  (`TauCeti.groupAlgebraLoopChainCohomologyAlgEquiv_symm_apply`).
* `TauCeti.bijective_cohomologyMap_loopChainToGroupAlgebraDGAlgHom`: for an aspherical space, the
  degree-zero truncation `C_*(Ω_b B; R) → R[π₁(B, b)]` is a quasi-isomorphism.
* `TauCeti.exists_cubicalChainDifferential_eq_of_loopChainToGroupAlgebra_eq_zero`: for an
  aspherical space, a cycle whose truncation vanishes is a boundary.
* `TauCeti.exists_cubicalChainDifferential_eq_and_loopChainToGroupAlgebra_eq`: for an aspherical
  space, a cycle whose truncation vanishes bounds a chain with any prescribed truncation.
* `TauCeti.TwistingCocycle.exists_twistedDifferential_eq_of_map_loopChainToGroupAlgebraDGAlgHom`:
  for an aspherical space, a cycle of a twisted complex with loop-chain coefficients whose
  truncation is a boundary over the group ring is a boundary.
* `TauCeti.cohomologyGrading_loopChainRight_eq_bot`,
  `TauCeti.loopChainRightCohomologyGradingZeroEquiv`: for an aspherical space, the cohomology of the
  loop chains as a right module over themselves is the group ring, concentrated in degree zero.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 2.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 4.21.
-/

public section

noncomputable section

open scoped Topology

universe u

namespace TauCeti

variable {B : Type u} [TopologicalSpace B] {b : B} (R : Type u) [CommRing R]

/-- Over an aspherical space, the class of a homogeneous cycle of the loop chain algebra is the
class of a zero chain: in dimension zero it is one, and in positive dimension the cycle is a
boundary, since the path components of the Moore loop space are weakly contractible. -/
private theorem quotientMk_mem_range_groupAlgebraToLoopChainCohomology
    (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b)) {i : ℤ} {z : loopChainAlgebra B b R}
    (hz : z ∈ cubicalChainGrading (MooreLoopSpace B b) R i)
    (hzc : z ∈ (loopChain_isDGAlgebra B b R).cycles) :
    Ideal.Quotient.mk (loopChain_isDGAlgebra B b R).boundaries.asIdeal ⟨z, hzc⟩ ∈
      (groupAlgebraToLoopChainCohomology B b R).range := by
  set h := loopChain_isDGAlgebra B b R
  rcases (mem_cubicalChainGrading_iff _ _).1 hz with rfl | ⟨n, y, -, rfl⟩
  · -- The zero cycle has the zero class.
    have h0 : (⟨0, hzc⟩ : h.cycles) = 0 := Subtype.ext (ZeroMemClass.coe_zero h.cycles).symm
    rw [h0, map_zero]
    exact zero_mem _
  cases n with
  | zero =>
    -- A cycle of dimension zero: its class is that of a zero chain.
    exact ⟨loopZeroChainToGroupAlgebra B b R y,
      groupAlgebraToLoopChainCohomology_loopZeroChainToGroupAlgebra B b R y⟩
  | succ k =>
    -- A cycle of positive dimension is a boundary.
    have hd := h.mem_cycles.1 hzc
    rw [cubicalChainDifferential_lof_succ] at hd
    have hdy : NormalizedCubicalChain.boundary (MooreLoopSpace B b) R k y = 0 := by
      simpa [DirectSum.lof_eq_of] using congrArg (fun w ↦ w k) hd
    obtain ⟨y', hy'⟩ :=
      NormalizedCubicalChain.exists_boundary_eq_of_forall_subsingleton_homotopyGroup
        (fun n γ ↦ (MooreLoopSpace.subsingleton_homotopyGroup_succ_iff γ n).2 (hB n)) hdy
    have hz' : (⟨cubicalChainLof (MooreLoopSpace B b) R (k + 1) y, hzc⟩ : h.cycles) =
        ⟨cubicalChainDifferential (MooreLoopSpace B b) R
          (cubicalChainLof (MooreLoopSpace B b) R (k + 2) y'), h.map_mem_cycles _⟩ :=
      Subtype.ext <| (congrArg _ hy'.symm).trans
        (cubicalChainDifferential_lof_succ _ _ (k + 1) y').symm
    rw [hz', h.quotientMk_map_eq_zero]
    exact zero_mem _

/-- **Over an aspherical space, the cohomology of the loop chain algebra is the group ring.** If
`π_(n + 2)(B, b)` vanishes for every `n`, every cohomology class of `C_*(Ω_b B; R)` is the class of
a zero chain. A homogeneous class of nonzero degree is represented by a positive-dimensional cycle
of the Moore loop space, which is a boundary since the path components of the Moore loop space are
weakly contractible. -/
theorem groupAlgebraToLoopChainCohomology_surjective
    (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b)) :
    Function.Surjective (groupAlgebraToLoopChainCohomology B b R) := by
  set h := loopChain_isDGAlgebra B b R
  intro x
  induction x using DirectSum.Decomposition.inductionOn h.cohomologyGrading with
  | zero => exact ⟨0, map_zero _⟩
  | add x x' hx hx' =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨a', rfl⟩ := hx'
    exact ⟨a + a', map_add _ a a'⟩
  | homogeneous x =>
    obtain ⟨x, hx⟩ := x
    obtain ⟨z, hz, rfl⟩ := h.mem_cohomologyGrading.1 hx
    exact quotientMk_mem_range_groupAlgebraToLoopChainCohomology R hB hz z.property

/-- **The cohomology of the loop chain algebra of an aspherical space.** If `π_(n + 2)(B, b)`
vanishes for every `n`, the inclusion of zeroth homology is an isomorphism
`R[π₁(B, b)] ≃ₐ[R] H(C_*(Ω_b B; R))`: the cohomology is the group ring, concentrated in degree
zero. -/
def groupAlgebraLoopChainCohomologyAlgEquiv (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b)) :
    MonoidAlgebra R (FundamentalGroup B b) ≃ₐ[R] (loopChain_isDGAlgebra B b R).Cohomology :=
  AlgEquiv.ofBijective (groupAlgebraToLoopChainCohomology B b R)
    ⟨groupAlgebraToLoopChainCohomology_injective B b R,
      groupAlgebraToLoopChainCohomology_surjective R hB⟩

@[simp]
theorem groupAlgebraLoopChainCohomologyAlgEquiv_apply
    (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b)) (a : MonoidAlgebra R (FundamentalGroup B b)) :
    groupAlgebraLoopChainCohomologyAlgEquiv R hB a = groupAlgebraToLoopChainCohomology B b R a :=
  (rfl)

/-- The inverse of `groupAlgebraLoopChainCohomologyAlgEquiv` is the degree-zero truncation
`C_*(Ω_b B; R) → R[π₁(B, b)]` on cohomology. -/
@[simp]
theorem groupAlgebraLoopChainCohomologyAlgEquiv_symm_apply
    (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b)) (x : (loopChain_isDGAlgebra B b R).Cohomology) :
    (groupAlgebraLoopChainCohomologyAlgEquiv R hB).symm x =
      (algEquivCohomologyOfZero (trivialGrading R (MonoidAlgebra R (FundamentalGroup B b)))).symm
        ((loopChainToGroupAlgebraDGAlgHom B b R).cohomologyMap x) := by
  obtain ⟨a, rfl⟩ := (groupAlgebraLoopChainCohomologyAlgEquiv R hB).surjective x
  rw [AlgEquiv.symm_apply_apply, groupAlgebraLoopChainCohomologyAlgEquiv_apply,
    cohomologyMap_loopChainToGroupAlgebraDGAlgHom_groupAlgebraToLoopChainCohomology,
    AlgEquiv.symm_apply_apply]

/-- **Over an aspherical space, the loop chain algebra is quasi-isomorphic to the group ring.** If
`π_(n + 2)(B, b)` vanishes for every `n`, the degree-zero truncation
`C_*(Ω_b B; R) → R[π₁(B, b)]` induces a bijection on cohomology. -/
theorem bijective_cohomologyMap_loopChainToGroupAlgebraDGAlgHom
    (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b)) :
    Function.Bijective (loopChainToGroupAlgebraDGAlgHom B b R).cohomologyMap := by
  have hcomp : ⇑(loopChainToGroupAlgebraDGAlgHom B b R).cohomologyMap ∘
      ⇑(groupAlgebraLoopChainCohomologyAlgEquiv R hB) =
        ⇑(algEquivCohomologyOfZero (trivialGrading R (MonoidAlgebra R (FundamentalGroup B b)))) :=
    funext (cohomologyMap_loopChainToGroupAlgebraDGAlgHom_groupAlgebraToLoopChainCohomology B b R)
  rw [← (Function.Bijective.of_comp_iff _
    (groupAlgebraLoopChainCohomologyAlgEquiv R hB).bijective), hcomp]
  exact (algEquivCohomologyOfZero _).bijective

/-- **Over an aspherical space, a cycle of the loop chain algebra is a boundary as soon as its
degree-zero truncation vanishes.** This is injectivity of the truncation
`C_*(Ω_b B; R) → R[π₁(B, b)]` on cohomology, read on representatives. -/
theorem exists_cubicalChainDifferential_eq_of_loopChainToGroupAlgebra_eq_zero
    (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b)) {z : loopChainAlgebra B b R}
    (hz : cubicalChainDifferential (MooreLoopSpace B b) R z = 0)
    (hT : loopChainToGroupAlgebra B b R z = 0) :
    ∃ w, cubicalChainDifferential (MooreLoopSpace B b) R w = z := by
  set h := loopChain_isDGAlgebra B b R
  have hc : (⟨z, h.mem_cycles.mpr hz⟩ : h.cycles) ∈ h.boundaries := by
    rw [← h.quotientMk_eq_zero_iff]
    set f := loopChainToGroupAlgebraDGAlgHom B b R
    apply (bijective_cohomologyMap_loopChainToGroupAlgebraDGAlgHom R hB).injective
    refine (DGAlgHom.cohomologyMap_mk f _).trans
      (Eq.trans ?_ (map_zero f.cohomologyMap.toAlgHom).symm)
    rw [IsDGAlgebra.quotientMk_eq_zero_iff, IsDGAlgebra.mem_boundaries,
      DGAlgHom.cyclesMap_apply_coe, loopChainToGroupAlgebraDGAlgHom_apply, hT]
    exact zero_mem _
  exact h.mem_boundaries.mp hc

/-! ### The loop chains as a right module over themselves -/

variable (B b) in
/-- **The degree-zero truncation on the cohomology of the loop chains as a right module over
themselves.** The truncation `C_*(Ω_b B; R) → R[π₁(B, b)]` kills boundaries, so it induces an
`R`-linear map on the cohomology of `C_*(Ω_b B; R)` acting on itself by right multiplication
(`TauCeti.IsDGAlgebra.isDGRightModule`): the class of a cycle goes to its truncation
(`TauCeti.loopChainRightCohomologyToGroupAlgebra_mk`). -/
def loopChainRightCohomologyToGroupAlgebra :
    (loopChain_isDGAlgebra B b R).isDGRightModule.Cohomology →ₗ[R]
      MonoidAlgebra R (FundamentalGroup B b) :=
  (LinearMap.homologyEquivOfEqZero (d := (0 : MonoidAlgebra R (FundamentalGroup B b) →ₗ[R] _))
      (LinearMap.zero_comp _) rfl).toLinearMap ∘ₗ
    LinearMap.homologyMap (e := 0) (loopChainToGroupAlgebra B b R).toLinearMap
      (loopChain_isDGAlgebra B b R).isDGRightModule.comp_self_eq_zero (LinearMap.zero_comp _)
      (LinearMap.ext fun a ↦ by simp) ∘ₗ
    (loopChain_isDGAlgebra B b R).isDGRightModule.cohomologyEquivHomology.toLinearMap

/-- The truncation on cohomology sends the class of a cycle to the truncation of the cycle. -/
@[simp]
theorem loopChainRightCohomologyToGroupAlgebra_mk
    (z : (loopChain_isDGAlgebra B b R).isDGRightModule.cycles) :
    loopChainRightCohomologyToGroupAlgebra B b R (Submodule.Quotient.mk z) =
      loopChainToGroupAlgebra B b R z := by
  simp [loopChainRightCohomologyToGroupAlgebra]

/-- The truncation on cohomology vanishes on the classes of nonzero degree. -/
theorem loopChainRightCohomologyToGroupAlgebra_eq_zero_of_mem {k : ℤ} (hk : k ≠ 0)
    {c : (loopChain_isDGAlgebra B b R).isDGRightModule.Cohomology}
    (hc : c ∈ (loopChain_isDGAlgebra B b R).isDGRightModule.cohomologyGrading k) :
    loopChainRightCohomologyToGroupAlgebra B b R c = 0 := by
  obtain ⟨z, hz, rfl⟩ := (loopChain_isDGAlgebra B b R).isDGRightModule.mem_cohomologyGrading.1 hc
  rw [loopChainRightCohomologyToGroupAlgebra_mk, loopChainToGroupAlgebra_eq_zero_of_mem hk hz]

/-- Every element of the group ring is the truncation of the class of a zero chain, a homogeneous
cycle of degree zero. -/
private theorem exists_mem_cohomologyGrading_zero_loopChainRightCohomologyToGroupAlgebra_eq
    (a : MonoidAlgebra R (FundamentalGroup B b)) :
    ∃ c ∈ (loopChain_isDGAlgebra B b R).isDGRightModule.cohomologyGrading 0,
      loopChainRightCohomologyToGroupAlgebra B b R c = a := by
  set hM := (loopChain_isDGAlgebra B b R).isDGRightModule
  obtain ⟨y, rfl⟩ := loopZeroChainToGroupAlgebra_surjective (R := R) (x := b) a
  have hy : cubicalChainLof (MooreLoopSpace B b) R 0 y ∈
      cubicalChainGrading (MooreLoopSpace B b) R 0 := by
    simpa using cubicalChainLof_mem (MooreLoopSpace B b) R y
  exact ⟨_, hM.quotientMk_mem_cohomologyGrading (z := ⟨_,
    hM.mem_cycles.2 (cubicalChainDifferential_lof_zero _ _ y)⟩) hy, by
      rw [loopChainRightCohomologyToGroupAlgebra_mk, loopChainToGroupAlgebra_lof_zero]⟩

/-- **The cohomology of the loop chains of an aspherical space, as a right module over
themselves, is the group ring.** If `π_(n + 2)(B, b)` vanishes for every `n`, the truncation
`H(C_*(Ω_b B; R)) → R[π₁(B, b)]` is bijective: a cycle whose truncation vanishes is a boundary,
and every element of the group ring is the truncation of a zero chain. -/
theorem loopChainRightCohomologyToGroupAlgebra_bijective
    (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b)) :
    Function.Bijective (loopChainRightCohomologyToGroupAlgebra B b R) := by
  set hM := (loopChain_isDGAlgebra B b R).isDGRightModule
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [loopChainRightCohomologyToGroupAlgebra_mk] at hc
    obtain ⟨w, hw⟩ := exists_cubicalChainDifferential_eq_of_loopChainToGroupAlgebra_eq_zero R hB
      (hM.mem_cycles.1 z.property) hc
    rw [hM.quotientMk_eq_zero_iff, hM.mem_boundaries]
    exact ⟨w, hw⟩
  · obtain ⟨c, -, hc⟩ :=
      exists_mem_cohomologyGrading_zero_loopChainRightCohomologyToGroupAlgebra_eq R a
    exact ⟨c, hc⟩

/-- **The cohomology of the loop chains of an aspherical space vanishes outside degree zero.** If
`π_(n + 2)(B, b)` vanishes for every `n`, the cohomology of `C_*(Ω_b B; R)` as a right module over
itself has no nonzero class of degree `k ≠ 0`. -/
theorem cohomologyGrading_loopChainRight_eq_bot (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b))
    {k : ℤ} (hk : k ≠ 0) : (loopChain_isDGAlgebra B b R).isDGRightModule.cohomologyGrading k = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun c hc ↦
    (loopChainRightCohomologyToGroupAlgebra_bijective R hB).injective <| by
      rw [loopChainRightCohomologyToGroupAlgebra_eq_zero_of_mem R hk hc, map_zero]

/-- **The cohomology of the loop chains of an aspherical space in degree zero is the group
ring.** If `π_(n + 2)(B, b)` vanishes for every `n`, the truncation identifies the degree-zero
cohomology of `C_*(Ω_b B; R)`, as a right module over itself, with `R[π₁(B, b)]`. -/
def loopChainRightCohomologyGradingZeroEquiv (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b)) :
    (loopChain_isDGAlgebra B b R).isDGRightModule.cohomologyGrading 0 ≃ₗ[R]
      MonoidAlgebra R (FundamentalGroup B b) :=
  LinearEquiv.ofBijective (loopChainRightCohomologyToGroupAlgebra B b R ∘ₗ
      ((loopChain_isDGAlgebra B b R).isDGRightModule.cohomologyGrading 0).subtype)
    ⟨(loopChainRightCohomologyToGroupAlgebra_bijective R hB).injective.comp
        Subtype.val_injective, fun a ↦ by
      obtain ⟨c, hc, rfl⟩ :=
        exists_mem_cohomologyGrading_zero_loopChainRightCohomologyToGroupAlgebra_eq R a
      exact ⟨⟨c, hc⟩, rfl⟩⟩

/-- The identification of the degree-zero cohomology with the group ring is the truncation. -/
@[simp]
theorem loopChainRightCohomologyGradingZeroEquiv_apply (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b))
    (c : (loopChain_isDGAlgebra B b R).isDGRightModule.cohomologyGrading 0) :
    loopChainRightCohomologyGradingZeroEquiv R hB c =
      loopChainRightCohomologyToGroupAlgebra B b R c :=
  (rfl)

/-- **Over an aspherical space, a cycle of the loop chain algebra with vanishing truncation bounds a
chain with any prescribed truncation.** If `π_(n + 2)(B, b)` vanishes for every `n` and the
degree-zero truncation `C_*(Ω_b B; R) → R[π₁(B, b)]` of a cycle `c` vanishes, then for every `a` in
the group ring there is a chain `u` with `∂u = c` whose truncation is `a`: `c` is a boundary, and
adding a zero chain, which is a cycle, with the missing truncation corrects the truncation. Since
the group ring has the zero differential, this says that the truncation is a quasi-isomorphism. -/
theorem exists_cubicalChainDifferential_eq_and_loopChainToGroupAlgebra_eq
    (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b)) {c : loopChainAlgebra B b R}
    (hc : cubicalChainDifferential (MooreLoopSpace B b) R c = 0)
    (hT : loopChainToGroupAlgebra B b R c = 0) (a : MonoidAlgebra R (FundamentalGroup B b)) :
    ∃ u, cubicalChainDifferential (MooreLoopSpace B b) R u = c ∧
      loopChainToGroupAlgebra B b R u = a := by
  obtain ⟨u, rfl⟩ :=
    exists_cubicalChainDifferential_eq_of_loopChainToGroupAlgebra_eq_zero R hB hc hT
  obtain ⟨y, hy⟩ := loopZeroChainToGroupAlgebra_surjective (R := R) (x := b)
    (a - loopChainToGroupAlgebra B b R u)
  refine ⟨u + cubicalChainLof (MooreLoopSpace B b) R 0 y, ?_, ?_⟩
  · rw [map_add, cubicalChainDifferential_lof_zero, add_zero]
  · rw [map_add, loopChainToGroupAlgebra_lof_zero, hy, add_sub_cancel]

/-! ### Twisted complexes over an aspherical space -/

variable {P : Type*} [Fintype P] {ind : P → ℤ}

/-- **Over an aspherical space, a cycle of a twisted complex with loop-chain coefficients is a
boundary as soon as its truncation is one.** Let `m` be a twisting cocycle over `C_*(Ω_b B; R)` on
finitely many generators, `u` a cycle of its free module `K_m`, written as a function on the
generators, and suppose that `π_(n + 2)(B, b)` vanishes for every `n`. If the truncation of `u`,
with values in `R[π₁(B, b)]`, is a boundary of the twisted complex of the truncated cocycle
`m.map (loopChainToGroupAlgebraDGAlgHom B b R)`, then `u` is a boundary. The truncation is a
quasi-isomorphism of DG algebras, so it induces a quasi-isomorphism of the free modules of `m` and
of its image (`exists_rowFiniteTwistedDifferential_eq_and_mapRange_add_eq`, in the namespace
`TauCeti.RowFiniteTwistingCocycle`), and this is its injectivity on cohomology. The twisted
complex over the group ring only sees the entries of `m` between generators whose indices differ
by one, since the truncation kills the chains of positive dimension. -/
theorem TwistingCocycle.exists_twistedDifferential_eq_of_map_loopChainToGroupAlgebraDGAlgHom
    (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b))
    (m : TwistingCocycle (R := R) (A := loopChainAlgebra B b R)
      (cubicalChainGrading (MooreLoopSpace B b) R) (cubicalChainDifferential (MooreLoopSpace B b) R)
      P ind)
    {u : P → loopChainAlgebra B b R}
    (hu : twistedDifferential m.m (cubicalChainGrading (MooreLoopSpace B b) R)
      (cubicalChainDifferential (MooreLoopSpace B b) R) u = 0)
    {v : P → MonoidAlgebra R (FundamentalGroup B b)}
    (hv : twistedDifferential (m.map (loopChainToGroupAlgebraDGAlgHom B b R)).m
        (trivialGrading R (MonoidAlgebra R (FundamentalGroup B b))) 0 v =
      loopChainToGroupAlgebra B b R ∘ u) :
    ∃ u', twistedDifferential m.m (cubicalChainGrading (MooreLoopSpace B b) R)
      (cubicalChainDifferential (MooreLoopSpace B b) R) u' = u := by
  set φ := loopChainToGroupAlgebraDGAlgHom B b R
  set E := Finsupp.linearEquivFunOnFinite R (loopChainAlgebra B b R) P
  set E' := Finsupp.linearEquivFunOnFinite R (MonoidAlgebra R (FundamentalGroup B b)) P
  -- Write the free modules as finitely supported functions, where the change of algebra applies.
  have hD (g : P →₀ loopChainAlgebra B b R) :
      E (rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
          (d := cubicalChainDifferential (MooreLoopSpace B b) R) m.toRowFinite.m g) =
        twistedDifferential m.m (cubicalChainGrading (MooreLoopSpace B b) R)
          (cubicalChainDifferential (MooreLoopSpace B b) R) (E g) := by
    have h := linearEquivFunOnFinite_rowFiniteTwistedDifferential (R := R)
      (A := loopChainAlgebra B b R) (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
      (d := cubicalChainDifferential (MooreLoopSpace B b) R) m.toRowFinite.m g
    simp only [TwistingCocycle.toRowFinite_m] at h
    exact h
  have hD' (g : P →₀ MonoidAlgebra R (FundamentalGroup B b)) :
      E' (rowFiniteTwistedDifferential (R := R) (A := MonoidAlgebra R (FundamentalGroup B b))
          (𝒜 := trivialGrading R (MonoidAlgebra R (FundamentalGroup B b))) (d := 0)
          (m.toRowFinite.map φ).m g) =
        twistedDifferential (m.map φ).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup B b))) 0 (E' g) := by
    rw [← TwistingCocycle.toRowFinite_map]
    have h := linearEquivFunOnFinite_rowFiniteTwistedDifferential (R := R)
      (A := MonoidAlgebra R (FundamentalGroup B b))
      (𝒜 := trivialGrading R (MonoidAlgebra R (FundamentalGroup B b))) (d := 0)
      (m.map φ).toRowFinite.m g
    simp only [TwistingCocycle.toRowFinite_m] at h
    exact h
  -- The truncation is a quasi-isomorphism, since the group ring has the zero differential.
  have hφ : ∀ c w, cubicalChainDifferential (MooreLoopSpace B b) R c = 0 →
      φ c = (0 : MonoidAlgebra R (FundamentalGroup B b) →ₗ[R] _) w →
      ∃ c' w', cubicalChainDifferential (MooreLoopSpace B b) R c' = c ∧
        φ c' + (0 : MonoidAlgebra R (FundamentalGroup B b) →ₗ[R] _) w' = w := fun c w hc hcw ↦ by
    obtain ⟨c', hc', hTc'⟩ := exists_cubicalChainDifferential_eq_and_loopChainToGroupAlgebra_eq R hB
      hc (by simpa [φ] using hcw) w
    exact ⟨c', 0, hc', by simpa [φ] using hTc'⟩
  obtain ⟨u', -, hu', -⟩ := m.toRowFinite.exists_rowFiniteTwistedDifferential_eq_and_mapRange_add_eq
    m.wellFounded_mem_support_toRowFinite φ hφ (u := E.symm u) (w := E'.symm v)
    (E.injective (by rw [hD, LinearEquiv.apply_symm_apply, hu, map_zero]))
    (E'.injective (by
      rw [hD', LinearEquiv.apply_symm_apply, hv]
      funext x
      simp [E, E', φ]))
  exact ⟨E u', by rw [← hD, hu', LinearEquiv.apply_symm_apply]⟩

end TauCeti
