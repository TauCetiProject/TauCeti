/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.Cycle

import TauCeti.GroupTheory.Perm.Cycle.Enumeration

/-!
# Fixed vectors and orbit sums over the cycles of irreducible components

Let `σ` be an automorphism of a finite root system over a field. For a component `C`, the image of
`RootPairing.Equiv.componentCycleMap`, the cycle sum on the vectors of the component space of `C`
fixed by the return map, is the space of `σ`-fixed vectors in the sum of the component spaces of the
cycle of `C` (`RootPairing.Equiv.range_componentCycleMap`). So if one component is chosen in every
cycle, the fixed space of `σ` is the direct sum of the fixed spaces of the return maps
(`RootPairing.Equiv.fixedSubmoduleEquivPi`). If moreover zero is not an orbit sum of `σ`, the
distinct orbit sums of `σ` are the disjoint union of those of the return maps
(`RootPairing.Equiv.sigmaFoldedIndicesEquiv`). If `σ` permutes the components in a single cycle, the
cycle sum is an isomorphism of fixed spaces (`RootPairing.Equiv.componentCycleLinearEquiv`).

## References

* J. R. Stembridge, *Folding by automorphisms*, note of 20 August 2008, p. 1, for the orbit sums.
-/

public section

namespace RootPairing.Equiv

open Finset Function

section CommRing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (σ : P.Aut)

/-- The cycle sum of a vector of the component space of `C` lies in the sum of the component spaces
of the cycle of `C`. -/
theorem componentCycleSum_mem_iSup_componentSpace (C : P.Component) {x : M}
    (hx : x ∈ P.componentSpace C) :
    σ.componentCycleSum C x ∈ ⨆ r : ℕ, P.componentSpace ((σ ^ r).componentEquiv C) := by
  rw [componentCycleSum_apply]
  exact sum_mem fun r _ ↦ Submodule.mem_iSup_of_mem r (weightMap_mem_componentSpace _ hx)

/-- The component spaces of the cycle of `C` project to zero at every component `D` of another
cycle. -/
theorem iSup_componentSpace_le_ker_componentProj [P.IsRootSystem] {C D : P.Component}
    (h : ¬ Equiv.Perm.SameCycle σ.componentEquiv C D) :
    ⨆ r : ℕ, P.componentSpace ((σ ^ r).componentEquiv C) ≤ LinearMap.ker (P.componentProj D) := by
  refine iSup_le fun r y hy ↦ LinearMap.mem_ker.mpr (componentProj_apply_of_ne (fun hr ↦ h ?_) hy)
  rw [← hr, componentEquiv_pow]
  exact Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)

/-- The cycle sum of a vector of the component space of `C` projects to zero at every component `D`
of another cycle. -/
theorem componentProj_componentCycleSum_of_not_sameCycle [P.IsRootSystem] {C D : P.Component}
    (h : ¬ Equiv.Perm.SameCycle σ.componentEquiv C D) {x : M} (hx : x ∈ P.componentSpace C) :
    P.componentProj D (σ.componentCycleSum C x) = 0 :=
  LinearMap.mem_ker.mp (σ.iSup_componentSpace_le_ker_componentProj h
    (σ.componentCycleSum_mem_iSup_componentSpace C hx))

end CommRing

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [Finite ι] [P.IsRootSystem] (σ : P.Aut) (C : P.Component)

/-! ### The fixed space as the direct sum over the component cycles -/

variable {C} in
/-- The cycle sum of a component has zero projection to the components of the other cycles. -/
@[simp]
theorem componentCycleProj_componentCycleMap_of_not_sameCycle {D : P.Component}
    (h : ¬ Equiv.Perm.SameCycle σ.componentEquiv C D)
    (u : LinearMap.fixedSubmodule (σ.componentReturn C).weightMap) :
    σ.componentCycleProj D (σ.componentCycleMap C u) = 0 := by
  rw [← Submodule.coe_eq_zero, coe_componentCycleProj_apply, coe_componentCycleMap_apply]
  exact σ.componentProj_componentCycleSum_of_not_sameCycle h (u : P.componentSpace C).prop

/-- If no other component `C k` is in the cycle of `C l`, the projection of a sum of cycle sums to
`C l` is the summand of `C l`. -/
theorem componentCycleProj_sum_componentCycleMap {κ : Type*} [Fintype κ] {C : κ → P.Component}
    {l : κ} (hC : ∀ k, k ≠ l → ¬ Equiv.Perm.SameCycle σ.componentEquiv (C k) (C l))
    (u : ∀ k, LinearMap.fixedSubmodule (σ.componentReturn (C k)).weightMap) :
    σ.componentCycleProj (C l) (∑ k, σ.componentCycleMap (C k) (u k)) = u l := by
  rw [map_sum, sum_eq_single_of_mem l (mem_univ l), componentCycleProj_componentCycleMap]
  exact fun k _ hkl ↦ σ.componentCycleProj_componentCycleMap_of_not_sameCycle (hC k hkl) _

/-- A vector fixed by `σ` is determined by its projections to one component of every cycle. -/
theorem ext_componentCycleProj {x y : LinearMap.fixedSubmodule σ.weightMap}
    (h : ∀ D, ∃ C, Equiv.Perm.SameCycle σ.componentEquiv C D ∧
      σ.componentCycleProj C x = σ.componentCycleProj C y) : x = y := by
  have := Fintype.ofFinite P.Component
  refine Subtype.ext ?_
  rw [← P.sum_componentProj (x : M), ← P.sum_componentProj (y : M)]
  refine sum_congr rfl fun D _ ↦ ?_
  obtain ⟨C, hCD, hxy⟩ := h D
  obtain ⟨r, hr⟩ := hCD.exists_nat_pow_eq
  rw [← componentEquiv_pow] at hr
  rw [componentProj_componentEquiv_pow σ C r hr x.prop,
    componentProj_componentEquiv_pow σ C r hr y.prop, ← coe_componentCycleProj_apply, hxy,
    coe_componentCycleProj_apply]

/-- **The range of the cycle sum.** The cycle sum of `C` maps the vectors fixed by the return map
onto the vectors fixed by `σ` in the sum of the component spaces of the cycle of `C`. Projection to
`C` is the inverse, by `RootPairing.Equiv.componentCycleProj_componentCycleMap`. -/
theorem range_componentCycleMap :
    LinearMap.range (σ.componentCycleMap C) =
      (⨆ r : ℕ, P.componentSpace ((σ ^ r).componentEquiv C)).comap
        (LinearMap.fixedSubmodule σ.weightMap).subtype := by
  refine le_antisymm ?_ fun x hx ↦ ⟨σ.componentCycleProj C x, σ.ext_componentCycleProj fun D ↦ ?_⟩
  · rintro _ ⟨u, rfl⟩
    rw [Submodule.mem_comap, Submodule.subtype_apply, coe_componentCycleMap_apply]
    exact σ.componentCycleSum_mem_iSup_componentSpace C (u : P.componentSpace C).prop
  by_cases h : Equiv.Perm.SameCycle σ.componentEquiv C D
  · exact ⟨C, h, σ.componentCycleProj_componentCycleMap C _⟩
  refine ⟨D, .refl _ _, ?_⟩
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
  rw [σ.componentCycleProj_componentCycleMap_of_not_sameCycle h, eq_comm, ← Submodule.coe_eq_zero,
    coe_componentCycleProj_apply]
  exact LinearMap.mem_ker.mp (σ.iSup_componentSpace_le_ker_componentProj h hx)

section Decomposition

variable {κ : Type*} (C : κ → P.Component)
  (hC : ∀ D, ∃! k, Equiv.Perm.SameCycle σ.componentEquiv (C k) D)

include hC in
private theorem bijective_pi_componentCycleProj :
    Bijective (LinearMap.pi fun k ↦ σ.componentCycleProj (C k)) := by
  have := Equiv.Perm.finite_of_existsUnique_sameCycle σ.componentEquiv C hC
  have := Fintype.ofFinite κ
  refine ⟨fun x y h ↦ σ.ext_componentCycleProj fun D ↦ ?_, fun u ↦
    ⟨∑ k, σ.componentCycleMap (C k) (u k), funext fun k ↦ ?_⟩⟩
  · obtain ⟨k, hk, -⟩ := hC D
    exact ⟨C k, hk, by simpa only [LinearMap.pi_apply] using congrFun h k⟩
  · rw [LinearMap.pi_apply, σ.componentCycleProj_sum_componentCycleMap fun _ hk ↦
      Equiv.Perm.pairwise_not_sameCycle_of_existsUnique_sameCycle _ C hC hk]

/-- **The fixed space is the direct sum over the component cycles.** Choose one component `C k` in
every cycle of components. The vectors fixed by `σ` are the families of vectors of the component
spaces of the `C k` fixed by the return maps: a fixed vector goes to its projections, and a family
to the sum of its cycle sums. -/
noncomputable def fixedSubmoduleEquivPi :
    LinearMap.fixedSubmodule σ.weightMap ≃ₗ[K]
      ∀ k, LinearMap.fixedSubmodule (σ.componentReturn (C k)).weightMap :=
  .ofBijective _ (σ.bijective_pi_componentCycleProj C hC)

@[simp]
theorem fixedSubmoduleEquivPi_apply (x : LinearMap.fixedSubmodule σ.weightMap) (k : κ) :
    σ.fixedSubmoduleEquivPi C hC x k = σ.componentCycleProj (C k) x := by
  rw [fixedSubmoduleEquivPi, LinearEquiv.ofBijective_apply, LinearMap.pi_apply]

@[simp]
theorem fixedSubmoduleEquivPi_symm_apply [Fintype κ]
    (u : ∀ k, LinearMap.fixedSubmodule (σ.componentReturn (C k)).weightMap) :
    (σ.fixedSubmoduleEquivPi C hC).symm u = ∑ k, σ.componentCycleMap (C k) (u k) := by
  rw [LinearEquiv.symm_apply_eq]
  refine funext fun k ↦ ?_
  rw [fixedSubmoduleEquivPi_apply, σ.componentCycleProj_sum_componentCycleMap fun _ hk ↦
    Equiv.Perm.pairwise_not_sameCycle_of_existsUnique_sameCycle _ C hC hk]

/-- Taking the projections of a fixed vector and then their cycle sums returns the vector. -/
@[simp↓]
theorem fixedSubmoduleEquivPi_symm_apply_apply (x : LinearMap.fixedSubmodule σ.weightMap) :
    (σ.fixedSubmoduleEquivPi C hC).symm (σ.fixedSubmoduleEquivPi C hC x) = x :=
  LinearEquiv.symm_apply_apply _ x

/-- Taking the cycle sums of a family and then the projections returns the family. -/
@[simp↓]
theorem fixedSubmoduleEquivPi_apply_symm_apply
    (u : ∀ k, LinearMap.fixedSubmodule (σ.componentReturn (C k)).weightMap) :
    σ.fixedSubmoduleEquivPi C hC ((σ.fixedSubmoduleEquivPi C hC).symm u) = u :=
  LinearEquiv.apply_symm_apply _ u

end Decomposition

/-- If `σ` permutes the components in a single cycle, the cycle sum of `C` is an isomorphism from
the vectors fixed by the return map to the vectors fixed by `σ`. Its inverse is projection. -/
noncomputable def componentCycleLinearEquiv (hC : ∀ D, Equiv.Perm.SameCycle σ.componentEquiv C D) :
    LinearMap.fixedSubmodule (σ.componentReturn C).weightMap ≃ₗ[K]
      LinearMap.fixedSubmodule σ.weightMap :=
  .ofLinearMap (σ.componentCycleMap C) (σ.componentCycleProj C)
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      exact σ.ext_componentCycleProj fun D ↦ ⟨C, hC D, σ.componentCycleProj_componentCycleMap C _⟩)
    (LinearMap.ext fun u ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, componentCycleProj_componentCycleMap])

@[simp]
theorem componentCycleLinearEquiv_apply (hC : ∀ D, Equiv.Perm.SameCycle σ.componentEquiv C D)
    (u : LinearMap.fixedSubmodule (σ.componentReturn C).weightMap) :
    σ.componentCycleLinearEquiv C hC u = σ.componentCycleMap C u := by
  rw [componentCycleLinearEquiv, LinearEquiv.coe_ofLinearMap]

@[simp]
theorem componentCycleLinearEquiv_symm_apply (hC : ∀ D, Equiv.Perm.SameCycle σ.componentEquiv C D)
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    (σ.componentCycleLinearEquiv C hC).symm x = σ.componentCycleProj C x := by
  rw [componentCycleLinearEquiv, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap]

/-- If `σ` permutes the components in a single cycle, projecting a fixed vector to `C` and then
taking the cycle sum returns the vector. -/
@[simp↓]
theorem componentCycleLinearEquiv_apply_symm_apply
    (hC : ∀ D, Equiv.Perm.SameCycle σ.componentEquiv C D)
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    σ.componentCycleLinearEquiv C hC ((σ.componentCycleLinearEquiv C hC).symm x) = x :=
  LinearEquiv.apply_symm_apply _ x

/-! ### Orbit sums over the component cycles -/

variable {C}

/-- The orbit sum of a root comes from the return-map fold of every component in the cycle of the
component of the root. -/
theorem orbitSum_mem_range_componentCycleIndex {i : ι}
    (h : Equiv.Perm.SameCycle σ.componentEquiv (P.componentOf i) C) :
    ⟨P.orbitSum σ i, P.orbitSum_mem_foldedIndices σ i⟩ ∈ Set.range (σ.componentCycleIndex C) := by
  obtain ⟨r, hr⟩ := h.exists_nat_pow_eq
  rw [← componentEquiv_pow, componentEquiv_componentOf] at hr
  refine ⟨⟨_, (P.componentPairing C).orbitSum_mem_foldedIndices _
    ⟨_, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hr⟩⟩, ?_⟩
  rw [componentCycleIndex_orbitSum]
  exact Subtype.ext (orbitSum_eq_of_mem (mem_orbitIndices_iff_exists_pow.mpr
    ⟨r, congr($(indexEquiv_pow σ r) i).symm⟩))

/-- If the components `C` and `D` are in different cycles and no folded root coming from `D` is
zero, no folded root comes from both `C` and `D`. -/
theorem disjoint_range_componentCycleIndex {D : P.Component}
    (h0 : ∀ v, (σ.componentCycleIndex D v : M) ≠ 0)
    (h : ¬ Equiv.Perm.SameCycle σ.componentEquiv C D) :
    Disjoint (Set.range (σ.componentCycleIndex C)) (Set.range (σ.componentCycleIndex D)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  refine (σ.mem_range_componentCycleIndex_iff (C := D) (h0 v)).mp (Set.mem_range_self v) ?_
  rw [hv, coe_componentCycleIndex_apply]
  exact σ.componentProj_componentCycleSum_of_not_sameCycle h u.val.prop

/-- If `σ` permutes the components in a single cycle, the embedding of the folded roots of the
return map of `C` into the folded roots of `σ` is a bijection. -/
theorem componentCycleIndex_bijective (hC : ∀ D, Equiv.Perm.SameCycle σ.componentEquiv C D) :
    Function.Bijective (σ.componentCycleIndex C) := by
  refine ⟨(σ.componentCycleIndex C).injective, fun ⟨_, hv⟩ ↦ ?_⟩
  obtain ⟨i, rfl⟩ := mem_foldedIndices.mp hv
  exact Set.mem_range.mp (σ.orbitSum_mem_range_componentCycleIndex (hC _).symm)

private theorem bijective_sigma_componentCycleIndex (h0 : 0 ∉ P.foldedIndices σ) {κ : Type*}
    (C : κ → P.Component) (hC : ∀ D, ∃! k, Equiv.Perm.SameCycle σ.componentEquiv (C k) D) :
    Bijective fun u : Σ k, (P.componentPairing (C k)).foldedIndices (σ.componentReturn (C k)) ↦
      σ.componentCycleIndex (C u.1) u.2 := by
  refine ⟨?_, fun ⟨_, hv⟩ ↦ ?_⟩
  · have hdisj : Pairwise (Disjoint on fun k ↦ Set.range (σ.componentCycleIndex (C k))) :=
      fun _ _ hkl ↦ σ.disjoint_range_componentCycleIndex (fun w hw ↦ h0 (hw ▸ Subtype.prop _))
        (Equiv.Perm.pairwise_not_sameCycle_of_existsUnique_sameCycle _ C hC hkl)
    exact (Function.Embedding.sigmaSet hdisj).injective.comp
      (_root_.Equiv.sigmaCongrRight fun k ↦
        .ofInjective _ (σ.componentCycleIndex (C k)).injective).injective
  · obtain ⟨i, rfl⟩ := mem_foldedIndices.mp hv
    obtain ⟨k, hk, -⟩ := hC (P.componentOf i)
    obtain ⟨u, hu⟩ := σ.orbitSum_mem_range_componentCycleIndex hk.symm
    exact ⟨⟨k, u⟩, hu⟩

/-- **The folded roots are the disjoint union of the roots of the summands.** Choose one component
`C k` in every cycle of components. If zero is not a folded root, the folded roots of `σ` are
indexed by the pairs of an index `k` and a folded root of the return map of `C k`. -/
noncomputable def sigmaFoldedIndicesEquiv (h0 : 0 ∉ P.foldedIndices σ) {κ : Type*}
    (C : κ → P.Component) (hC : ∀ D, ∃! k, Equiv.Perm.SameCycle σ.componentEquiv (C k) D) :
    (Σ k, (P.componentPairing (C k)).foldedIndices (σ.componentReturn (C k))) ≃
      P.foldedIndices σ :=
  .ofBijective _ (σ.bijective_sigma_componentCycleIndex h0 C hC)

@[simp low]
theorem sigmaFoldedIndicesEquiv_apply (h0 : 0 ∉ P.foldedIndices σ) {κ : Type*}
    (C : κ → P.Component) (hC : ∀ D, ∃! k, Equiv.Perm.SameCycle σ.componentEquiv (C k) D)
    (u : Σ k, (P.componentPairing (C k)).foldedIndices (σ.componentReturn (C k))) :
    σ.sigmaFoldedIndicesEquiv h0 C hC u = σ.componentCycleIndex (C u.1) u.2 := by
  rw [sigmaFoldedIndicesEquiv, _root_.Equiv.ofBijective_apply]

/-- The inverse sends the image of a folded root `u` of the return map of `C k` to the pair
`⟨k, u⟩`. -/
@[simp]
theorem sigmaFoldedIndicesEquiv_symm_componentCycleIndex (h0 : 0 ∉ P.foldedIndices σ) {κ : Type*}
    (C : κ → P.Component) (hC : ∀ D, ∃! k, Equiv.Perm.SameCycle σ.componentEquiv (C k) D) (k : κ)
    (u : (P.componentPairing (C k)).foldedIndices (σ.componentReturn (C k))) :
    (σ.sigmaFoldedIndicesEquiv h0 C hC).symm (σ.componentCycleIndex (C k) u) = ⟨k, u⟩ := by
  rw [_root_.Equiv.symm_apply_eq, sigmaFoldedIndicesEquiv_apply]

/-- The inverse sends the `σ`-orbit sum of a root of `C k` to the pair of `k` and the orbit sum of
that root under the return map of `C k`. -/
@[simp]
theorem sigmaFoldedIndicesEquiv_symm_orbitSum (h0 : 0 ∉ P.foldedIndices σ) {κ : Type*}
    (C : κ → P.Component) (hC : ∀ D, ∃! k, Equiv.Perm.SameCycle σ.componentEquiv (C k) D) (k : κ)
    (i : (C k).supp) :
    (σ.sigmaFoldedIndicesEquiv h0 C hC).symm ⟨_, P.orbitSum_mem_foldedIndices σ i⟩ =
      ⟨k, ⟨_, (P.componentPairing (C k)).orbitSum_mem_foldedIndices _ i⟩⟩ := by
  rw [← componentCycleIndex_orbitSum, sigmaFoldedIndicesEquiv_symm_componentCycleIndex]

end RootPairing.Equiv
