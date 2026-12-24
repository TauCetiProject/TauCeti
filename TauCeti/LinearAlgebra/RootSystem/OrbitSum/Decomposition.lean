/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Component

import TauCeti.LinearAlgebra.RootSystem.Component.Decomposition

/-!
# The decomposition of an orbit-sum fold over the component cycles

Let `σ` be an automorphism of a finite root system over a field. In every realization of the fold by
`σ`, the summands of different component cycles are orthogonal. With
`RootPairing.Equiv.fixedSubmoduleEquivPi` and, if zero is not an orbit sum of `σ`,
`RootPairing.Equiv.sigmaFoldedIndicesEquiv`, this makes the realized fold the orthogonal direct sum
of the summands of one component of every cycle. If `σ` permutes the components in a single cycle,
there is one summand, and in characteristic zero the cycle sum is an equivalence of based root
pairings between the two realizations (`RootPairing.OrbitSumRealization.componentCycleEquiv`). When
the return map is moreover the identity, the component pairing of `C` with its base is equivalent
to the fold.

## References

* J. R. Stembridge, *Folding by automorphisms*, note of 20 August 2008, p. 1, for the orbit sums.
-/

public section

namespace RootPairing.OrbitSumRealization

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [Finite ι] [P.IsRootSystem]
  {b : P.Base} {σ : P.Aut} {C : P.Component} (F : P.OrbitSumRealization b σ)
  (G : (P.componentPairing C).OrbitSumRealization (b.componentBase C) (σ.componentReturn C))

/-- The roots of the summands of two different component cycles are orthogonal in every realization
of the fold by `σ`. -/
theorem isOrthogonal_componentCycleIndex {D : P.Component}
    (h : ¬ Equiv.Perm.SameCycle σ.componentEquiv C D)
    (u : (P.componentPairing C).foldedIndices (σ.componentReturn C))
    (v : (P.componentPairing D).foldedIndices (σ.componentReturn D)) :
    F.pairing.IsOrthogonal (σ.componentCycleIndex C u) (σ.componentCycleIndex D v) := by
  by_cases h0 : 0 ∈ P.foldedIndices σ
  · -- A reduced root pairing with the root zero has no other root.
    have hz : F.pairing.root ⟨0, h0⟩ = 0 := Submodule.coe_eq_zero.mp (F.coe_root _)
    have hroot (w : P.foldedIndices σ) : F.pairing.root w = 0 := by
      simpa only [hz, neg_zero, or_self] using
        IsReduced.eq_or_eq_neg (P := F.pairing) w ⟨0, h0⟩ fun hl ↦ hl.ne_zero 1 hz
    constructor <;> rw [← root_coroot'_eq_pairing, hroot, map_zero]
  have hmem {E : P.Component} {w : P.foldedIndices σ} : w ∈ Set.range (σ.componentCycleIndex E) ↔
      σ.componentCycleProj E (F.pairing.root w) ≠ 0 := by
    rw [Ne, ← Submodule.coe_eq_zero, Equiv.coe_componentCycleProj_apply, coe_root]
    exact σ.mem_range_componentCycleIndex_iff fun hw ↦ h0 (hw ▸ w.prop)
  have hzero {E : P.Component} {w : P.foldedIndices σ}
      (hw : w ∉ Set.range (σ.componentCycleIndex E)) :
      σ.componentCycleProj E (F.pairing.root w) = 0 := not_ne_iff.mp (mt hmem.mpr hw)
  have hpair {A B : P.Component} (hAB : ¬ Equiv.Perm.SameCycle σ.componentEquiv A B)
      (x : (P.componentPairing A).foldedIndices (σ.componentReturn A))
      (y : (P.componentPairing B).foldedIndices (σ.componentReturn B)) :
      F.pairing.pairing (σ.componentCycleIndex A x) (σ.componentCycleIndex B y) = 0 := by
    have hdisj := σ.disjoint_range_componentCycleIndex (fun w hw ↦ h0 (hw ▸ Subtype.prop _)) hAB
    by_contra hp
    -- Otherwise the reflection of the first root in the second one belongs to both summands.
    refine hdisj.notMem_of_mem_left (a := F.pairing.reflectionPerm (σ.componentCycleIndex B y)
      (σ.componentCycleIndex A x)) ?_ ?_ <;>
      rw [hmem, root_reflectionPerm, reflection_apply_root, map_sub, map_smul]
    · rw [hzero (hdisj.notMem_of_mem_right (Set.mem_range_self y)), smul_zero, sub_zero]
      exact hmem.mp (Set.mem_range_self x)
    · rw [hzero (hdisj.notMem_of_mem_left (Set.mem_range_self x)), zero_sub, neg_ne_zero]
      exact smul_ne_zero hp (hmem.mp (Set.mem_range_self y))
  exact ⟨hpair h u v, hpair (mt .symm h) v u⟩

section SingleCycle

variable [CharZero K] (hC : ∀ D, Equiv.Perm.SameCycle σ.componentEquiv C D)

/-- **Folding a single component cycle.** In characteristic zero, if `σ` permutes the components in
a single cycle, the cycle sum is an equivalence of root pairings from every realization of the fold
of the component `C` by its return map to every realization of the fold by `σ`. -/
noncomputable def componentCycleEquiv : G.pairing.Equiv F.pairing :=
  .mk' G.pairing F.pairing (σ.componentCycleLinearEquiv C hC)
    (.ofBijective _ (σ.componentCycleIndex_bijective hC)) fun u ↦ by
      rw [Equiv.componentCycleLinearEquiv_apply, _root_.Equiv.ofBijective_apply,
        F.componentCycleMap_root G]

@[simp]
theorem weightMap_componentCycleEquiv_apply
    (x : LinearMap.fixedSubmodule (σ.componentReturn C).weightMap) :
    (F.componentCycleEquiv G hC).weightMap x = σ.componentCycleMap C x := by
  rw [componentCycleEquiv, Equiv.weightMap_mk'_apply, Equiv.componentCycleLinearEquiv_apply]

/-- The inverse of the equivalence of a single component cycle is the projection to `C` on
weights. -/
@[simp]
theorem weightEquiv_componentCycleEquiv_symm_apply (x : LinearMap.fixedSubmodule σ.weightMap) :
    (F.componentCycleEquiv G hC).weightEquiv.symm x = σ.componentCycleProj C x := by
  rw [LinearEquiv.symm_apply_eq, Equiv.weightEquiv_apply, weightMap_componentCycleEquiv_apply,
    ← σ.componentCycleLinearEquiv_symm_apply C hC, ← σ.componentCycleLinearEquiv_apply C hC,
    LinearEquiv.apply_symm_apply]

/-- The weight map of the equivalence of a single component cycle cancels its inverse. -/
@[simp↓]
theorem weightMap_componentCycleEquiv_weightEquiv_symm
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    (F.componentCycleEquiv G hC).weightMap ((F.componentCycleEquiv G hC).weightEquiv.symm x) = x :=
  Equiv.weightMap_weightEquiv_symm _ x

/-- The weight equivalence of a single component cycle cancels its inverse. -/
@[simp↓]
theorem weightEquiv_componentCycleEquiv_apply_symm_apply
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    (F.componentCycleEquiv G hC).weightEquiv ((F.componentCycleEquiv G hC).weightEquiv.symm x) =
      x :=
  LinearEquiv.apply_symm_apply _ x

@[simp low]
theorem indexEquiv_componentCycleEquiv_apply
    (u : (P.componentPairing C).foldedIndices (σ.componentReturn C)) :
    (F.componentCycleEquiv G hC).indexEquiv u = σ.componentCycleIndex C u := by
  rw [componentCycleEquiv, Equiv.indexEquiv_mk', _root_.Equiv.ofBijective_apply]

/-- The inverse of the equivalence of a single component cycle recovers a folded root of the return
map of `C` from its image. -/
@[simp]
theorem indexEquiv_componentCycleEquiv_symm_componentCycleIndex
    (u : (P.componentPairing C).foldedIndices (σ.componentReturn C)) :
    (F.componentCycleEquiv G hC).indexEquiv.symm (σ.componentCycleIndex C u) = u := by
  rw [_root_.Equiv.symm_apply_eq, indexEquiv_componentCycleEquiv_apply]

/-- The inverse of the equivalence of a single component cycle sends the `σ`-orbit sum of a root of
`C` to its orbit sum under the return map. -/
@[simp]
theorem indexEquiv_componentCycleEquiv_symm_orbitSum (i : C.supp) :
    (F.componentCycleEquiv G hC).indexEquiv.symm ⟨_, P.orbitSum_mem_foldedIndices σ i⟩ =
      ⟨_, (P.componentPairing C).orbitSum_mem_foldedIndices _ i⟩ := by
  rw [← Equiv.componentCycleIndex_orbitSum, indexEquiv_componentCycleEquiv_symm_componentCycleIndex]

/-- In characteristic zero, the equivalence of a single component cycle carries the base of the fold
of `C` to the base of the fold by `σ`. -/
@[simp]
theorem map_componentCycleEquiv_base : G.base.map (F.componentCycleEquiv G hC) = F.base := by
  classical
  refine Base.ext (Finset.ext fun v ↦ ?_)
  obtain ⟨u, rfl⟩ := (F.componentCycleEquiv G hC).indexEquiv.surjective v
  rw [Base.support_map_eq, (F.componentCycleEquiv G hC).indexEquiv.injective.mem_finset_image,
    indexEquiv_componentCycleEquiv_apply, F.componentCycleIndex_mem_support_iff G]

include hC in
/-- In characteristic zero, if `σ` permutes the components in a single cycle and the return map of
`C` is the identity, there is an equivalence from the component pairing of `C` to every realization
of the fold by `σ` that is the cycle sum on weights and carries the base of `C` to the base of the
fold. -/
theorem exists_equiv_of_componentReturn_eq_one (h1 : σ.componentReturn C = 1) :
    ∃ e : (P.componentPairing C).Equiv F.pairing, (b.componentBase C).map e = F.base ∧
      ∀ x, (e.weightMap x : M) = σ.componentCycleSum C x := by
  have htop : LinearMap.fixedSubmodule (σ.componentReturn C).weightMap = ⊤ := by
    rw [h1, Equiv.toHom_one, Hom.weightMap_one, LinearMap.fixedSubmodule_eq_top_iff]
  have hrange : Set.range (P.componentPairing C).root =
      (P.componentPairing C).foldedIndices (σ.componentReturn C) := by
    rw [h1, foldedIndices_one]
  let f := (LinearEquiv.ofTop _ htop).symm ≪≫ₗ σ.componentCycleLinearEquiv C hC
  let g := ((_root_.Equiv.ofInjective _ (P.componentPairing C).root.injective).trans
    (Set.equivOfEq hrange)).trans (.ofBijective _ (σ.componentCycleIndex_bijective hC))
  have hf (x : P.componentSpace C) : (f x : M) = σ.componentCycleSum C x := by
    simp only [f, LinearEquiv.trans_apply, Equiv.componentCycleLinearEquiv_apply,
      Equiv.coe_componentCycleMap_apply, LinearEquiv.coe_ofTop_symm_apply]
  have hg (i : C.supp) : (g i : M) = σ.componentCycleSum C ((P.componentPairing C).root i) := by
    simp only [g, _root_.Equiv.trans_apply, _root_.Equiv.ofBijective_apply,
      Equiv.coe_componentCycleIndex_apply, Set.equivOfEq_apply, _root_.Equiv.ofInjective_apply]
  let e : (P.componentPairing C).Equiv F.pairing :=
    .mk' _ _ f g fun i ↦ Subtype.ext (by rw [hf, coe_root, hg])
  classical
  -- The simple roots of `C` go to simple roots of the fold, and the two bases have the same size.
  refine ⟨e, Base.ext (Finset.eq_of_subset_of_card_le ?_ ?_), fun x ↦ ?_⟩
  · rw [Base.support_map_eq, Finset.image_subset_iff]
    refine fun i hi ↦ F.mem_support_base_iff.mpr ⟨i, (b.mem_support_componentBase C).mp hi, ?_⟩
    rw [Equiv.indexEquiv_mk', hg, ← σ.componentCycleSum_orbitSum, h1, orbitSum_one]
  · rw [← Module.finrank_eq_card_finset_basis F.base.toWeightBasis,
      ← Module.finrank_eq_card_finset_basis ((b.componentBase C).map e).toWeightBasis]
  · rw [Equiv.weightMap_mk'_apply, hf]

end SingleCycle

end RootPairing.OrbitSumRealization
