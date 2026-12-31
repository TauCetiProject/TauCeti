/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Component
public import TauCeti.LinearAlgebra.RootSystem.Pi

import TauCeti.LinearAlgebra.RootSystem.Component.Decomposition
import TauCeti.LinearAlgebra.RootSystem.Reduced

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

For any number of cycles, choose one component `C k` in every cycle. In characteristic zero the
realized fold by `σ` is equivalent, as a based root pairing, to the orthogonal sum
`RootPairing.pi` of realized folds of the `C k` by their return maps
(`RootPairing.OrbitSumRealization.piComponentCycleEquiv`): on weights the equivalence adds up the
cycle sums, and its inverse projects to the `C k`. So the folded roots are the disjoint union of the
roots of the summands, each placed in its own factor.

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
    have hroot := F.pairing.root_eq_zero_of_root_eq_zero (i := ⟨0, h0⟩)
      (Submodule.coe_eq_zero.mp (F.coe_root _))
    constructor <;> rw [← root_coroot'_eq_pairing, hroot, map_zero]
  have hmem {E : P.Component} {w : P.foldedIndices σ} :=
    F.mem_range_componentCycleIndex_iff (C := E) h0 (v := w)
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
  let f := (LinearEquiv.ofTop _ htop).symm ≪≫ₗ σ.componentCycleLinearEquiv C hC
  let g := ((P.componentPairing C).foldedIndicesOneEquiv.trans
    (Set.equivOfEq (by rw [h1]))).trans (.ofBijective _ (σ.componentCycleIndex_bijective hC))
  have hf (x : P.componentSpace C) : (f x : M) = σ.componentCycleSum C x := by
    simp only [f, LinearEquiv.trans_apply, Equiv.componentCycleLinearEquiv_apply,
      Equiv.coe_componentCycleMap_apply, LinearEquiv.coe_ofTop_symm_apply]
  have hg (i : C.supp) : (g i : M) = σ.componentCycleSum C ((P.componentPairing C).root i) := by
    simp only [g, _root_.Equiv.trans_apply, _root_.Equiv.ofBijective_apply,
      Equiv.coe_componentCycleIndex_apply, Set.equivOfEq_apply, coe_foldedIndicesOneEquiv_apply]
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

namespace RootPairing.OrbitSumRealization

/-! ### The fold as an orthogonal sum over the component cycles -/

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] {P : RootPairing ι K M N} [Finite ι] [P.IsRootSystem] {b : P.Base} {σ : P.Aut}
  (F : P.OrbitSumRealization b σ) {κ : Type*} [Fintype κ] [DecidableEq κ] {C : κ → P.Component}
  (G : ∀ k, (P.componentPairing (C k)).OrbitSumRealization (b.componentBase (C k))
    (σ.componentReturn (C k)))
  (hC : ∀ D, ∃! k, Equiv.Perm.SameCycle σ.componentEquiv (C k) D)

/-- **The fold as an orthogonal sum over the component cycles.** Choose one component `C k` in
every cycle of components. In characteristic zero, every realization of the fold by `σ` is
equivalent to the orthogonal sum of realizations of the folds of the `C k` by their return maps: on
weights the equivalence adds up the cycle sums, and it sends the root `u` of the summand `k` to its
cycle sum. -/
noncomputable def piComponentCycleEquiv : (RootPairing.pi fun k ↦ (G k).pairing).Equiv F.pairing :=
  .mk' _ _ (σ.fixedSubmoduleEquivPi C hC).symm
    (σ.sigmaFoldedIndicesEquiv F.zero_notMem_foldedIndices C hC) fun u ↦ by
      rw [Equiv.fixedSubmoduleEquivPi_symm_apply, root_pi, Equiv.sigmaFoldedIndicesEquiv_apply,
        ← F.componentCycleMap_root (G u.1), Finset.sum_eq_single u.1
          (fun k _ hk ↦ by rw [Pi.single_eq_of_ne hk, map_zero]) (by simp), Pi.single_eq_same]

/-- On weights, the equivalence of the orthogonal sum with the fold adds up the cycle sums. -/
@[simp]
theorem weightMap_piComponentCycleEquiv_apply
    (u : ∀ k, LinearMap.fixedSubmodule (σ.componentReturn (C k)).weightMap) :
    (F.piComponentCycleEquiv G hC).weightMap u = ∑ k, σ.componentCycleMap (C k) (u k) := by
  rw [piComponentCycleEquiv, Equiv.weightMap_mk'_apply, Equiv.fixedSubmoduleEquivPi_symm_apply]

/-- The inverse of the equivalence of the orthogonal sum with the fold projects a fixed weight to
the chosen components. -/
@[simp]
theorem weightEquiv_piComponentCycleEquiv_symm_apply (x : LinearMap.fixedSubmodule σ.weightMap)
    (k : κ) :
    (F.piComponentCycleEquiv G hC).weightEquiv.symm x k = σ.componentCycleProj (C k) x := by
  have h : (F.piComponentCycleEquiv G hC).weightEquiv = (σ.fixedSubmoduleEquivPi C hC).symm :=
    LinearEquiv.ext fun u ↦ by
      rw [Equiv.weightEquiv_apply, piComponentCycleEquiv, Equiv.weightMap_mk'_apply]
  rw [h, LinearEquiv.symm_symm, Equiv.fixedSubmoduleEquivPi_apply]

/-- The weight map of the equivalence of the orthogonal sum with the fold cancels its inverse. -/
@[simp↓]
theorem weightMap_piComponentCycleEquiv_weightEquiv_symm
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    (F.piComponentCycleEquiv G hC).weightMap ((F.piComponentCycleEquiv G hC).weightEquiv.symm x) =
      x :=
  Equiv.weightMap_weightEquiv_symm _ x

/-- The weight equivalence of the orthogonal sum with the fold cancels its inverse. -/
@[simp↓]
theorem weightEquiv_piComponentCycleEquiv_apply_symm_apply
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    (F.piComponentCycleEquiv G hC).weightEquiv
      ((F.piComponentCycleEquiv G hC).weightEquiv.symm x) = x :=
  LinearEquiv.apply_symm_apply _ x

/-- The inverse weight equivalence of the orthogonal sum with the fold cancels its weight map. -/
@[simp↓]
theorem weightEquiv_piComponentCycleEquiv_symm_weightMap
    (u : ∀ k, LinearMap.fixedSubmodule (σ.componentReturn (C k)).weightMap) :
    (F.piComponentCycleEquiv G hC).weightEquiv.symm ((F.piComponentCycleEquiv G hC).weightMap u) =
      u :=
  Equiv.weightEquiv_symm_weightMap _ u

/-- The inverse weight equivalence of the orthogonal sum with the fold cancels the weight
equivalence. -/
@[simp↓]
theorem weightEquiv_piComponentCycleEquiv_symm_apply_apply
    (u : ∀ k, LinearMap.fixedSubmodule (σ.componentReturn (C k)).weightMap) :
    (F.piComponentCycleEquiv G hC).weightEquiv.symm ((F.piComponentCycleEquiv G hC).weightEquiv u) =
      u :=
  LinearEquiv.symm_apply_apply _ u

/-- The equivalence of the orthogonal sum with the fold sends the root `u` of the summand `k` to its
cycle sum. -/
@[simp low]
theorem indexEquiv_piComponentCycleEquiv_apply
    (u : Σ k, (P.componentPairing (C k)).foldedIndices (σ.componentReturn (C k))) :
    (F.piComponentCycleEquiv G hC).indexEquiv u = σ.componentCycleIndex (C u.1) u.2 := by
  rw [piComponentCycleEquiv, Equiv.indexEquiv_mk', Equiv.sigmaFoldedIndicesEquiv_apply]

/-- The inverse of the equivalence of the orthogonal sum with the fold recovers a folded root of the
return map of `C k` from its image. -/
@[simp]
theorem indexEquiv_piComponentCycleEquiv_symm_componentCycleIndex (k : κ)
    (u : (P.componentPairing (C k)).foldedIndices (σ.componentReturn (C k))) :
    (F.piComponentCycleEquiv G hC).indexEquiv.symm (σ.componentCycleIndex (C k) u) = ⟨k, u⟩ := by
  rw [_root_.Equiv.symm_apply_eq, indexEquiv_piComponentCycleEquiv_apply]

/-- The inverse of the equivalence of the orthogonal sum with the fold sends the `σ`-orbit sum of a
root of `C k` to the orbit sum of that root under the return map of `C k`, in the summand `k`. -/
@[simp]
theorem indexEquiv_piComponentCycleEquiv_symm_orbitSum (k : κ) (i : (C k).supp) :
    (F.piComponentCycleEquiv G hC).indexEquiv.symm ⟨_, P.orbitSum_mem_foldedIndices σ i⟩ =
      ⟨k, ⟨_, (P.componentPairing (C k)).orbitSum_mem_foldedIndices _ i⟩⟩ := by
  rw [← Equiv.componentCycleIndex_orbitSum,
    indexEquiv_piComponentCycleEquiv_symm_componentCycleIndex]

/-- The equivalence of the orthogonal sum with the fold carries the orthogonal sum of the bases of
the summands to the base of the fold. -/
@[simp]
theorem map_piComponentCycleEquiv_base :
    (Base.pi fun k ↦ (G k).base).map (F.piComponentCycleEquiv G hC) = F.base := by
  classical
  refine Base.ext (Finset.ext fun v ↦ ?_)
  obtain ⟨u, rfl⟩ := (F.piComponentCycleEquiv G hC).indexEquiv.surjective v
  rw [Base.support_map_eq, (F.piComponentCycleEquiv G hC).indexEquiv.injective.mem_finset_image,
    indexEquiv_piComponentCycleEquiv_apply, F.componentCycleIndex_mem_support_iff (G u.1),
    Base.mem_support_pi_iff]

end RootPairing.OrbitSumRealization
