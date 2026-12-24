/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.SimpleFactor
import TauCeti.LinearAlgebra.RootSystem.RootSpan

/-!
# A root pairing as the orthogonal sum of its simple factors

Let `P` be a finite root pairing over a field `K` of characteristic zero, with weights `M` and
coweights `N`. It need not be crystallographic, and its roots need not span `M`. This file
decomposes `M` and `N` along the simple factors of `P` (`RootPairing.simpleFactorPairing`):

* `M` is the direct sum of the root spans of the simple factors and of the space `P.corootKer` of
  the weights on which every coroot vanishes (`RootPairing.simpleFactorDecomposition`);
* `N` is the direct sum of the coroot spans of the simple factors and of the space
  `P.flip.corootKer` of the coweights on which every root vanishes
  (`RootPairing.simpleFactorCorootDecomposition`);
* the pairing of `M` and `N` is the orthogonal sum of the pairings of the simple factors and of its
  restriction to `P.corootKer` and `P.flip.corootKer`
  (`RootPairing.toLinearMap_eq_add_sum_simpleFactorPairing`).

## Implementation notes

The components of `P.flip` are equal to those of `P` only propositionally
(`RootPairing.nonorthogonalGraph_flip`), so `P.flip.simpleFactorProj` is not indexed by the simple
factors of `P`. The projection of a coweight to a simple factor of `P`
(`RootPairing.simpleFactorCorootProj`) is therefore defined by duality, from the perfect pairing of
the simple factor.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.2.
-/

public section

open Submodule

namespace RootPairing

/-- Maps `p k : V → W k` are jointly surjective if there are maps `j k : W k → V` such that
`p k ∘ j k` is the identity and `p k ∘ j l = 0` for `k ≠ l`. -/
private theorem range_pi_eq_top {K V κ : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [Finite κ] {W : κ → Type*} [∀ k, AddCommMonoid (W k)] [∀ k, Module K (W k)]
    (p : ∀ k, V →ₗ[K] W k) (j : ∀ k, W k → V) (hself : ∀ k w, p k (j k w) = w)
    (hne : ∀ k l, l ≠ k → ∀ w, p k (j l w) = 0) : LinearMap.range (LinearMap.pi p) = ⊤ := by
  have := Fintype.ofFinite κ
  refine LinearMap.range_eq_top.mpr fun z ↦ ⟨∑ k, j k (z k), funext fun k ↦ ?_⟩
  rw [LinearMap.pi_apply, map_sum, Finset.sum_eq_single k (fun l _ hl ↦ hne k l hl _)
    (fun hk ↦ (hk (Finset.mem_univ k)).elim), hself]

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] (P : RootPairing ι K M N) (C : P.SimpleFactor)

/-! ### Weights -/

/-- The weights with zero projection to every simple factor are those on which every coroot
vanishes. -/
theorem ker_pi_simpleFactorProj :
    LinearMap.ker (LinearMap.pi P.simpleFactorProj) = P.corootKer := by
  have := Fintype.ofFinite P.SimpleFactor
  ext x
  refine ⟨fun h ↦ ?_, fun h ↦ funext fun C ↦ P.simpleFactorProj_of_mem_corootKer C h⟩
  have hC (C : P.SimpleFactor) : P.simpleFactorProj C x = 0 := congrFun h C
  rw [← rootSpanProj_eq_zero_iff, ← Submodule.coe_eq_zero, ← sum_coe_simpleFactorProj]
  simp [hC]

/-- **The weights of a root pairing are the direct sum of the weights on which every coroot
vanishes and of the root spans of the simple factors.** -/
noncomputable def simpleFactorDecomposition :
    M ≃ₗ[K] P.corootKer × ∀ C : P.SimpleFactor, (P.restrictScalars' K).componentSpace C :=
  LinearMap.equivProdOfSurjectiveOfIsCompl
    (P.corootKer.projectionOnto (P.rootSpan K) P.isCompl_rootSpan_corootKer.symm)
    (LinearMap.pi P.simpleFactorProj) (range_projectionOnto _)
    (range_pi_eq_top _ (fun _ x ↦ ((x : P.rootSpan K) : M)) P.simpleFactorProj_coe
      fun _ _ h ↦ P.simpleFactorProj_coe_of_ne h)
    (by rw [ker_projectionOnto, ker_pi_simpleFactorProj]; exact P.isCompl_rootSpan_corootKer)

@[simp]
theorem simpleFactorDecomposition_apply_snd (x : M) :
    (P.simpleFactorDecomposition x).2 C = P.simpleFactorProj C x := (rfl)

@[simp]
theorem coe_simpleFactorDecomposition_apply_fst (x : M) :
    ((P.simpleFactorDecomposition x).1 : M) = x - P.rootSpanProj x := by
  have h := P.isCompl_rootSpan_corootKer
  rw [P.rootSpanProj_eq_iff.mpr (sub_projection_mem h x)]
  exact projection_eq_self_sub_projection h x

/-- The inverse of the decomposition of the weights adds up the components. -/
theorem simpleFactorDecomposition_symm_apply [Fintype P.SimpleFactor]
    (z : P.corootKer × ∀ C : P.SimpleFactor, (P.restrictScalars' K).componentSpace C) :
    P.simpleFactorDecomposition.symm z = z.1 + ∑ C, ((z.2 C : P.rootSpan K) : M) := by
  obtain ⟨x, rfl⟩ := P.simpleFactorDecomposition.surjective z
  simp [sum_coe_simpleFactorProj]

/-! ### Coweights -/

/-- The pairing of a weight with a coweight in the coroot span of a simple factor depends only on
the projection of the weight to that factor. -/
theorem simpleFactorPairing_toLinearMap_simpleFactorProj (x : M)
    (y : (P.restrictScalars' K).corootComponentSpace C) :
    (P.simpleFactorPairing C).toLinearMap (P.simpleFactorProj C x) y =
      P.toLinearMap x (y : P.corootSpan K) := by
  suffices h : (P.simpleFactorPairing C).toLinearMap (P.simpleFactorProj C x) =
      P.toLinearMap x ∘ₗ (P.corootSpan K).subtype ∘ₗ
        ((P.restrictScalars' K).corootComponentSpace C).subtype from LinearMap.congr_fun h y
  refine LinearMap.ext_on_range (v := (P.simpleFactorPairing C).coroot)
    IsRootSystem.span_coroot_eq_top fun i ↦ ?_
  simp only [LinearMap.comp_apply, subtype_apply, coe_simpleFactorPairing_coroot]
  exact P.coroot'_simpleFactorProj C i x

variable {C} in
/-- The root span of a simple factor is orthogonal to the coroot spans of the others. -/
theorem toLinearMap_eq_zero_of_simpleFactor_ne {D : P.SimpleFactor} (h : C ≠ D)
    (x : (P.restrictScalars' K).componentSpace C)
    (y : (P.restrictScalars' K).corootComponentSpace D) :
    P.toLinearMap (x : P.rootSpan K) (y : P.corootSpan K) = 0 := by
  rw [← simpleFactorPairing_toLinearMap_simpleFactorProj, P.simpleFactorProj_coe_of_ne h, map_zero,
    LinearMap.zero_apply]

/-- The **projection of a coweight to a simple factor**: the element of the coroot span of the
factor on which the weights in the root span of the factor take the same values. -/
noncomputable def simpleFactorCorootProj :
    N →ₗ[K] (P.restrictScalars' K).corootComponentSpace C :=
  (P.simpleFactorPairing C).flip.toPerfPair.symm.toLinearMap ∘ₗ
    ((P.rootSpan K).subtype ∘ₗ ((P.restrictScalars' K).componentSpace C).subtype).dualMap ∘ₗ
      P.toLinearMap.flip

/-- The pairing of a coweight with a weight in the root span of a simple factor depends only on
the projection of the coweight to that factor. -/
theorem simpleFactorPairing_toLinearMap_simpleFactorCorootProj
    (x : (P.restrictScalars' K).componentSpace C) (y : N) :
    (P.simpleFactorPairing C).toLinearMap x (P.simpleFactorCorootProj C y) =
      P.toLinearMap (x : P.rootSpan K) y :=
  LinearMap.congr_fun ((P.simpleFactorPairing C).flip.toPerfPair.apply_symm_apply
    (((P.rootSpan K).subtype ∘ₗ ((P.restrictScalars' K).componentSpace C).subtype).dualMap
      (P.toLinearMap.flip y))) x

variable {P C} in
/-- The projection of a coweight to a simple factor is determined by the values on it of the
weights in the root span of the factor. -/
theorem simpleFactorCorootProj_eq_iff {y : N}
    {z : (P.restrictScalars' K).corootComponentSpace C} :
    P.simpleFactorCorootProj C y = z ↔ ∀ x : (P.restrictScalars' K).componentSpace C,
      P.toLinearMap (x : P.rootSpan K) y =
        P.toLinearMap (x : P.rootSpan K) (z : P.corootSpan K) := by
  rw [← (P.simpleFactorPairing C).flip.toPerfPair.injective.eq_iff, LinearMap.ext_iff]
  refine forall_congr' fun x ↦ ?_
  -- both sides of the first equation are values of the pairing of the simple factor
  change (P.simpleFactorPairing C).toLinearMap x (P.simpleFactorCorootProj C y) =
    (P.simpleFactorPairing C).toLinearMap x z ↔ _
  rw [simpleFactorPairing_toLinearMap_simpleFactorCorootProj, simpleFactorPairing_toLinearMap_apply]

/-- The projection fixes the coweights in the coroot span of `C`. -/
@[simp]
theorem simpleFactorCorootProj_coe (y : (P.restrictScalars' K).corootComponentSpace C) :
    P.simpleFactorCorootProj C ((y : P.corootSpan K) : N) = y :=
  simpleFactorCorootProj_eq_iff.mpr fun _ ↦ rfl

variable {C} in
/-- The projection to `C` vanishes on the coroot spans of the other simple factors. -/
theorem simpleFactorCorootProj_coe_of_ne {D : P.SimpleFactor} (h : D ≠ C)
    (y : (P.restrictScalars' K).corootComponentSpace D) :
    P.simpleFactorCorootProj C ((y : P.corootSpan K) : N) = 0 :=
  simpleFactorCorootProj_eq_iff.mpr fun x ↦ by
    simp [P.toLinearMap_eq_zero_of_simpleFactor_ne h.symm]

/-- The projection of a coroot of `C`. -/
@[simp]
theorem simpleFactorCorootProj_coroot (i : C.supp) :
    P.simpleFactorCorootProj C (P.coroot i) = (P.simpleFactorPairing C).coroot i := by
  rw [← coe_simpleFactorPairing_coroot, simpleFactorCorootProj_coe]

/-- The projection of a coroot of another simple factor vanishes. -/
theorem simpleFactorCorootProj_coroot_of_notMem {i : ι} (hi : i ∉ C.supp) :
    P.simpleFactorCorootProj C (P.coroot i) = 0 := by
  rw [← P.coe_simpleFactorPairing_coroot ((P.restrictScalars' K).componentOf i) ⟨i, rfl⟩]
  exact P.simpleFactorCorootProj_coe_of_ne hi _

/-- The projection vanishes on the coweights on which every root vanishes. -/
theorem simpleFactorCorootProj_of_mem_corootKer {y : N} (hy : y ∈ P.flip.corootKer) :
    P.simpleFactorCorootProj C y = 0 :=
  simpleFactorCorootProj_eq_iff.mpr fun x ↦ by
    simp [toLinearMap_apply_eq_zero_of_mem_rootSpan hy (x : P.rootSpan K).property]

/-- **The projections of a coweight to the simple factors add up to its projection to the coroot
span.** -/
theorem sum_coe_simpleFactorCorootProj [Fintype P.SimpleFactor] (y : N) :
    ∑ C, ((P.simpleFactorCorootProj C y : P.corootSpan K) : N) = P.flip.rootSpanProj y := by
  rw [← Submodule.coe_sum]
  refine congrArg Subtype.val (P.flip.rootSpanProj_eq_iff.mpr
    (P.flip.mem_corootKer.mpr fun i ↦ ?_)).symm
  let C : P.SimpleFactor := (P.restrictScalars' K).componentOf i
  -- the coroots of `P.flip` are the roots of `P`, and `P.root i` lies in the root span of `C`
  change P.toLinearMap (P.root i) (y - (∑ D, P.simpleFactorCorootProj D y : P.corootSpan K)) = 0
  rw [← P.coe_simpleFactorPairing_root C ⟨i, rfl⟩, map_sub, sub_eq_zero, Submodule.coe_sum, map_sum,
    Finset.sum_eq_single C (fun D _ hD ↦ P.toLinearMap_eq_zero_of_simpleFactor_ne hD.symm _ _)
    (fun h ↦ (h (Finset.mem_univ C)).elim), ← simpleFactorPairing_toLinearMap_apply,
    simpleFactorPairing_toLinearMap_simpleFactorCorootProj]

/-- The coweights with zero projection to every simple factor are those on which every root
vanishes. -/
theorem ker_pi_simpleFactorCorootProj :
    LinearMap.ker (LinearMap.pi P.simpleFactorCorootProj) = P.flip.corootKer := by
  have := Fintype.ofFinite P.SimpleFactor
  ext y
  refine ⟨fun h ↦ ?_, fun h ↦ funext fun C ↦ P.simpleFactorCorootProj_of_mem_corootKer C h⟩
  have hC (C : P.SimpleFactor) : P.simpleFactorCorootProj C y = 0 := congrFun h C
  rw [← rootSpanProj_eq_zero_iff, ← Submodule.coe_eq_zero, ← sum_coe_simpleFactorCorootProj]
  simp [hC]

/-- **The coweights of a root pairing are the direct sum of the coweights on which every root
vanishes and of the coroot spans of the simple factors.** -/
noncomputable def simpleFactorCorootDecomposition :
    N ≃ₗ[K] P.flip.corootKer ×
      ∀ C : P.SimpleFactor, (P.restrictScalars' K).corootComponentSpace C :=
  LinearMap.equivProdOfSurjectiveOfIsCompl
    (P.flip.corootKer.projectionOnto (P.flip.rootSpan K) P.flip.isCompl_rootSpan_corootKer.symm)
    (LinearMap.pi P.simpleFactorCorootProj) (range_projectionOnto _)
    (range_pi_eq_top _ (fun _ y ↦ ((y : P.corootSpan K) : N)) P.simpleFactorCorootProj_coe
      fun _ _ h ↦ P.simpleFactorCorootProj_coe_of_ne h)
    (by
      rw [ker_projectionOnto, ker_pi_simpleFactorCorootProj]
      exact P.flip.isCompl_rootSpan_corootKer)

@[simp]
theorem simpleFactorCorootDecomposition_apply_snd (y : N) :
    (P.simpleFactorCorootDecomposition y).2 C = P.simpleFactorCorootProj C y := (rfl)

@[simp]
theorem coe_simpleFactorCorootDecomposition_apply_fst (y : N) :
    ((P.simpleFactorCorootDecomposition y).1 : N) = y - P.flip.rootSpanProj y := by
  have h := P.flip.isCompl_rootSpan_corootKer
  rw [P.flip.rootSpanProj_eq_iff.mpr (sub_projection_mem h y)]
  exact projection_eq_self_sub_projection h y

/-- The inverse of the decomposition of the coweights adds up the components. -/
theorem simpleFactorCorootDecomposition_symm_apply [Fintype P.SimpleFactor]
    (z : P.flip.corootKer ×
      ∀ C : P.SimpleFactor, (P.restrictScalars' K).corootComponentSpace C) :
    P.simpleFactorCorootDecomposition.symm z = z.1 + ∑ C, ((z.2 C : P.corootSpan K) : N) := by
  obtain ⟨y, rfl⟩ := P.simpleFactorCorootDecomposition.surjective z
  simp [sum_coe_simpleFactorCorootProj]

/-! ### The orthogonal sum -/

/-- **A root pairing is the orthogonal sum of its simple factors and of a pairing without roots**:
the pairing of a weight with a coweight is the sum of the pairings of their projections to the
simple factors and of the pairing of their components in `P.corootKer` and `P.flip.corootKer`. -/
theorem toLinearMap_eq_add_sum_simpleFactorPairing [Fintype P.SimpleFactor] (x : M) (y : N) :
    P.toLinearMap x y =
      P.toLinearMap (P.simpleFactorDecomposition x).1 (P.simpleFactorCorootDecomposition y).1 +
        ∑ C, (P.simpleFactorPairing C).toLinearMap (P.simpleFactorProj C x)
          (P.simpleFactorCorootProj C y) := by
  have hx : P.toLinearMap (P.simpleFactorDecomposition x).1 (P.flip.rootSpanProj y) = 0 :=
    P.flip.toLinearMap_apply_eq_zero_of_mem_rootSpan (P.simpleFactorDecomposition x).1.property
      (P.flip.rootSpanProj y).property
  rw [coe_simpleFactorCorootDecomposition_apply_fst, map_sub, hx, sub_zero,
    coe_simpleFactorDecomposition_apply_fst, map_sub, LinearMap.sub_apply,
    ← sum_coe_simpleFactorProj, map_sum, LinearMap.sum_apply]
  simp only [simpleFactorPairing_toLinearMap_simpleFactorCorootProj, sub_add_cancel]

end RootPairing
