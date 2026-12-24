/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.SimpleFactor
import TauCeti.LinearAlgebra.Pi.Decomposition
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

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.2.
-/

public section

open Submodule

namespace RootPairing

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] (P : RootPairing ι K M N)

/-! ### Weights -/

/-- The weights with zero projection to every simple factor are those on which every coroot
vanishes. -/
theorem ker_pi_simpleFactorProj :
    LinearMap.ker (LinearMap.pi P.simpleFactorProj) = P.corootKer := by
  have := Fintype.ofFinite P.SimpleFactor
  ext x
  simp only [LinearMap.ker_pi, mem_iInf, LinearMap.mem_ker]
  refine ⟨fun h ↦ ?_, fun h C ↦ P.simpleFactorProj_of_mem_corootKer C h⟩
  rw [← rootSpanProj_eq_zero_iff, ← Submodule.coe_eq_zero, ← sum_coe_simpleFactorProj]
  simp [h]

/-- **The weights of a root pairing are the direct sum of the weights on which every coroot
vanishes and of the root spans of the simple factors.** -/
noncomputable def simpleFactorDecomposition :
    M ≃ₗ[K] P.corootKer × ∀ C : P.SimpleFactor, (P.restrictScalars' K).componentSpace C :=
  LinearMap.equivProdOfSurjectiveOfIsCompl
    (P.corootKer.projectionOnto (P.rootSpan K) P.isCompl_rootSpan_corootKer.symm)
    (LinearMap.pi P.simpleFactorProj) (range_projectionOnto _)
    (LinearMap.range_pi_eq_top
      (J := fun C ↦ (P.rootSpan K).subtype ∘ₗ ((P.restrictScalars' K).componentSpace C).subtype)
      (fun C ↦ LinearMap.ext (P.simpleFactorProj_coe C))
      fun _ _ h ↦ LinearMap.ext (P.simpleFactorProj_coe_of_ne h.symm))
    (by rw [ker_projectionOnto, ker_pi_simpleFactorProj]; exact P.isCompl_rootSpan_corootKer)

@[simp]
theorem simpleFactorDecomposition_apply_snd (C : P.SimpleFactor) (x : M) :
    (P.simpleFactorDecomposition x).2 C = P.simpleFactorProj C x := (rfl)

@[simp]
theorem coe_simpleFactorDecomposition_apply_fst (x : M) :
    ((P.simpleFactorDecomposition x).1 : M) = x - P.rootSpanProj x := by
  have h := P.isCompl_rootSpan_corootKer
  have hp :
      P.rootSpanProj x = (P.rootSpan K).projectionOnto P.corootKer h x :=
    P.rootSpanProj_eq_iff.mpr <| by
      rw [coe_projectionOnto_apply]
      exact sub_projection_mem h x
  rw [hp, simpleFactorDecomposition, LinearMap.equivProdOfSurjectiveOfIsCompl_apply,
    coe_projectionOnto_apply, coe_projectionOnto_apply, projection_eq_self_sub_projection h]

/-- The inverse of the decomposition of the weights adds up the components. -/
theorem simpleFactorDecomposition_symm_apply [Fintype P.SimpleFactor]
    (z : P.corootKer × ∀ C : P.SimpleFactor, (P.restrictScalars' K).componentSpace C) :
    P.simpleFactorDecomposition.symm z = z.1 + ∑ C, ((z.2 C : P.rootSpan K) : M) := by
  obtain ⟨x, rfl⟩ := P.simpleFactorDecomposition.surjective z
  simp [sum_coe_simpleFactorProj]

/-! ### Coweights -/

/-- The coweights with zero projection to every simple factor are those on which every root
vanishes. -/
theorem ker_pi_simpleFactorCorootProj :
    LinearMap.ker (LinearMap.pi P.simpleFactorCorootProj) = P.flip.corootKer := by
  have := Fintype.ofFinite P.SimpleFactor
  ext y
  simp only [LinearMap.ker_pi, mem_iInf, LinearMap.mem_ker]
  refine ⟨fun h ↦ ?_, fun h C ↦ P.simpleFactorCorootProj_of_mem_corootKer C h⟩
  rw [← rootSpanProj_eq_zero_iff, ← Submodule.coe_eq_zero, ← sum_coe_simpleFactorCorootProj]
  simp [h]

/-- **The coweights of a root pairing are the direct sum of the coweights on which every root
vanishes and of the coroot spans of the simple factors.** -/
noncomputable def simpleFactorCorootDecomposition :
    N ≃ₗ[K] P.flip.corootKer ×
      ∀ C : P.SimpleFactor, (P.restrictScalars' K).corootComponentSpace C :=
  LinearMap.equivProdOfSurjectiveOfIsCompl
    (P.flip.corootKer.projectionOnto (P.flip.rootSpan K) P.flip.isCompl_rootSpan_corootKer.symm)
    (LinearMap.pi P.simpleFactorCorootProj) (range_projectionOnto _)
    (LinearMap.range_pi_eq_top
      (J := fun C ↦
        (P.corootSpan K).subtype ∘ₗ ((P.restrictScalars' K).corootComponentSpace C).subtype)
      (fun C ↦ LinearMap.ext (P.simpleFactorCorootProj_coe C))
      fun _ _ h ↦ LinearMap.ext (P.simpleFactorCorootProj_coe_of_ne h.symm))
    (by
      rw [ker_projectionOnto, ker_pi_simpleFactorCorootProj]
      exact P.flip.isCompl_rootSpan_corootKer)

@[simp]
theorem simpleFactorCorootDecomposition_apply_snd (C : P.SimpleFactor) (y : N) :
    (P.simpleFactorCorootDecomposition y).2 C = P.simpleFactorCorootProj C y := (rfl)

@[simp]
theorem coe_simpleFactorCorootDecomposition_apply_fst (y : N) :
    ((P.simpleFactorCorootDecomposition y).1 : N) = y - P.flip.rootSpanProj y := by
  have h := P.flip.isCompl_rootSpan_corootKer
  have hp :
      P.flip.rootSpanProj y = (P.flip.rootSpan K).projectionOnto P.flip.corootKer h y :=
    P.flip.rootSpanProj_eq_iff.mpr <| by
      rw [coe_projectionOnto_apply]
      exact sub_projection_mem h y
  rw [hp, simpleFactorCorootDecomposition, LinearMap.equivProdOfSurjectiveOfIsCompl_apply,
    coe_projectionOnto_apply, coe_projectionOnto_apply, projection_eq_self_sub_projection h]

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
