/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Opus 5
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
public import TauCeti.LinearAlgebra.LinearPMap.Shift
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Maximality of self-adjoint partial operators

Since taking the adjoint reverses extension order on densely defined partial linear maps
(`LinearPMap.adjoint_anti`), a self-adjoint partial operator on a Hilbert space over
an `RCLike` scalar field has no proper formally self-adjoint extension
(`LinearPMap.eq_of_le_of_isFormalAdjoint`) and in particular no proper self-adjoint extension
(`LinearPMap.eq_of_le_of_isSelfAdjoint`). So if the adjoint of a densely defined `A` is
self-adjoint, it is the only self-adjoint extension of `A`
(`IsSelfAdjoint.eq_of_le_of_adjoint_eq`). If a densely defined `A` has a self-adjoint extension,
then the deficiency space `ker (A† - c)` vanishes for a nonreal `c` only if `ker (A† - conj c)`
does (`IsSelfAdjoint.ker_subScalar_adjoint_conj_eq_bot`): an operator with exactly one vanishing
deficiency space has no self-adjoint extension.

For a self-adjoint extension `B` of `A`, the domain of `A` is a core precisely when its closure
is self-adjoint (`IsSelfAdjoint.hasCore_domain_iff_isSelfAdjoint_closure`), or equivalently for
densely defined `A`, when `A† = B` (`IsSelfAdjoint.hasCore_domain_iff_adjoint_eq`).

Conversely, one vanishing deficiency subspace pins a densely defined `A ≤ B` with `B` self-adjoint
down to `B`: if `N_c(A) = ker (A† - c)` is zero for one nonreal `c`, then `A† = B` and the closure
of `A` is `B` (`IsSelfAdjoint.adjoint_eq_of_le_of_deficiencySubspace_eq_bot`,
`IsSelfAdjoint.closure_eq_of_le_of_deficiencySubspace_eq_bot`). Indeed, for `y` in the domain of
`A†`, surjectivity of `c - B` gives `x` in the domain of `B` with `c x - B x = c y - A† y`, and
`y - x` is then an eigenvector of `A†` for `c`, hence zero. As the self-adjoint `B` has no nonreal
eigenvalue, `N_{c'}(A)` then vanishes for every nonreal `c'`
(`IsSelfAdjoint.deficiencySubspace_eq_bot_of_le_of_deficiencySubspace_eq_bot`). This is the form of
von Neumann's criterion used to recognize a core of a self-adjoint operator. The first step only
uses that `c - B` is surjective
(`IsSelfAdjoint.adjoint_eq_of_le_of_smul_sub_surjective_of_deficiencySubspace_eq_bot`), so for a
semibounded `B` a real `c` below the lower bound can be used instead
(`IsSelfAdjoint.adjoint_eq_of_le_of_deficiencySubspace_eq_bot_of_lt`).

Adapted from the Kitware DKPS formalization,
`ForTauCeti/Analysis/InnerProductSpace/LinearPMap/SelfAdjointMaximal.lean`,
and generalized from `ℂ` to arbitrary `RCLike` scalars.
-/

public section

namespace LinearPMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A self-adjoint partial operator has no proper formally self-adjoint extension. -/
theorem eq_of_le_of_isFormalAdjoint {A B : H →ₗ.[𝕜] H}
    (hA : IsSelfAdjoint A) (hB : B.IsFormalAdjoint B) (hAB : A ≤ B) : A = B :=
  le_antisymm hAB <|
    (hB.le_adjoint (hA.dense_domain.mono hAB.1)).trans
      ((adjoint_anti hAB hA.dense_domain).trans_eq (isSelfAdjoint_def.mp hA))

/-- A self-adjoint partial operator cannot be properly extended to another
self-adjoint partial operator. -/
theorem eq_of_le_of_isSelfAdjoint {A B : H →ₗ.[𝕜] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hAB : A ≤ B) : A = B :=
  eq_of_le_of_isFormalAdjoint hA hB.isFormalAdjoint hAB

/-- **Uniqueness of the self-adjoint extension.** If the adjoint of a densely defined `A` is a
self-adjoint operator `S`, then `S` is the only self-adjoint extension of `A`. -/
theorem _root_.IsSelfAdjoint.eq_of_le_of_adjoint_eq {A B S : H →ₗ.[𝕜] H}
    (hS : IsSelfAdjoint S) (hB : IsSelfAdjoint B) (hAB : A ≤ B) (hA : Dense (A.domain : Set H))
    (h : A† = S) : B = S :=
  eq_of_le_of_isSelfAdjoint hB hS <|
    (isSelfAdjoint_def.mp hB).ge.trans ((adjoint_anti hAB hA).trans_eq h)

/-- A restriction of a self-adjoint operator has self-adjoint closure exactly when its
domain is a core. -/
theorem _root_.IsSelfAdjoint.hasCore_domain_iff_isSelfAdjoint_closure {A B : H →ₗ.[𝕜] H}
    (hB : IsSelfAdjoint B) (hAB : A ≤ B) :
    B.HasCore A.domain ↔ IsSelfAdjoint A.closure := by
  rw [hasCore_domain_iff_closure_eq hAB]
  refine ⟨fun h ↦ h.symm ▸ hB, fun h ↦ ?_⟩
  have hc := hB.isClosed
  exact eq_of_le_of_isSelfAdjoint h hB ((hc.isClosable.closure_mono hAB).trans_eq hc.closure_eq)

/-- A densely defined restriction of a self-adjoint operator has the original operator as
its adjoint exactly when its domain is a core. -/
theorem _root_.IsSelfAdjoint.hasCore_domain_iff_adjoint_eq {A B : H →ₗ.[𝕜] H}
    (hB : IsSelfAdjoint B) (hAB : A ≤ B) (hd : Dense (A.domain : Set H)) :
    B.HasCore A.domain ↔ A† = B := by
  have hc := hB.isClosed.isClosable.leIsClosable hAB
  rw [hasCore_domain_iff_closure_eq hAB, ← adjoint_adjoint_eq_closure hc hd]
  constructor
  · intro h
    rw [← adjoint_adjoint (adjoint_isClosed hd) (dense_adjoint_domain hc), h]
    exact isSelfAdjoint_def.mp hB
  · intro h
    rw [h]
    exact isSelfAdjoint_def.mp hB

/-- **A vanishing deficiency subspace at a surjective shift determines the adjoint.** Let `B` be a
self-adjoint extension of a densely defined `A` and `c` a scalar for which `c - B` is surjective.
If the deficiency subspace `N_c(A) = ker (A† - c)` is zero, then `A† = B`. -/
theorem _root_.IsSelfAdjoint.adjoint_eq_of_le_of_smul_sub_surjective_of_deficiencySubspace_eq_bot
    {A B : H →ₗ.[𝕜] H}
    (hB : IsSelfAdjoint B) (hAB : A ≤ B) (hA : Dense (A.domain : Set H)) {c : 𝕜}
    (hc : Function.Surjective fun x : B.domain ↦ c • (x : H) - B x)
    (h : A.deficiencySubspace c = ⊥) : A† = B := by
  have hBA : B ≤ A† := (isSelfAdjoint_def.mp hB).ge.trans (adjoint_anti hAB hA)
  -- `c - A†` is injective because its kernel is `N_c(A) = 0`.
  refine (eq_of_le_of_smul_sub_surjective_of_injective hBA hc ?_).symm
  rw [← funext (A†.smulSub_apply c), ← LinearMap.ker_eq_bot, ker_smulSub_eq_bot_iff, ← h]
  ext x
  rw [mem_ker_subScalar_iff, mem_deficiencySubspace_iff_adjoint hA]

/-- **One vanishing deficiency subspace determines the adjoint.** Let `B` be a self-adjoint
extension of a densely defined `A` and `c` a nonreal scalar. If the deficiency subspace
`N_c(A) = ker (A† - c)` is zero, then `A† = B`. -/
theorem _root_.IsSelfAdjoint.adjoint_eq_of_le_of_deficiencySubspace_eq_bot {A B : H →ₗ.[𝕜] H}
    (hB : IsSelfAdjoint B) (hAB : A ≤ B) (hA : Dense (A.domain : Set H)) {c : 𝕜}
    (hc : RCLike.im c ≠ 0) (h : A.deficiencySubspace c = ⊥) : A† = B :=
  hB.adjoint_eq_of_le_of_smul_sub_surjective_of_deficiencySubspace_eq_bot hAB hA
    (hB.smul_sub_surjective hc) h

/-- **A vanishing deficiency subspace below a lower bound determines the adjoint.** Let `B` be a
self-adjoint extension of a densely defined `A` with `γ ‖x‖ ^ 2 ≤ re ⟪B x, x⟫` on the domain of `B`,
and let `t < γ` be real. If the deficiency subspace `N_t(A) = ker (A† - t)` is zero, then
`A† = B`. -/
theorem _root_.IsSelfAdjoint.adjoint_eq_of_le_of_deficiencySubspace_eq_bot_of_lt
    {A B : H →ₗ.[𝕜] H} (hB : IsSelfAdjoint B) (hAB : A ≤ B) (hA : Dense (A.domain : Set H))
    {γ t : ℝ} (hγ : ∀ x : B.domain, γ * ‖(x : H)‖ ^ 2 ≤ RCLike.re (inner 𝕜 (B x) (x : H)))
    (ht : t < γ) (h : A.deficiencySubspace (t : 𝕜) = ⊥) : A† = B :=
  hB.adjoint_eq_of_le_of_smul_sub_surjective_of_deficiencySubspace_eq_bot hAB hA
    (hB.smul_sub_surjective_of_norm_le (sub_pos.2 ht) (sub_mul_norm_le_norm_smul_sub hγ t)) h

/-- **One vanishing deficiency subspace forces all of them to vanish.** Let `B` be a self-adjoint
extension of a densely defined `A`. If the deficiency subspace `N_c(A) = ker (A† - c)` is zero for
one nonreal `c`, then `N_{c'}(A)` is zero for every nonreal `c'`: indeed `A† = B`, and the
self-adjoint `B` has no nonreal eigenvalue. -/
theorem _root_.IsSelfAdjoint.deficiencySubspace_eq_bot_of_le_of_deficiencySubspace_eq_bot
    {A B : H →ₗ.[𝕜] H} (hB : IsSelfAdjoint B) (hAB : A ≤ B) (hA : Dense (A.domain : Set H))
    {c : 𝕜} (hc : RCLike.im c ≠ 0) (h : A.deficiencySubspace c = ⊥) {c' : 𝕜}
    (hc' : RCLike.im c' ≠ 0) : A.deficiencySubspace c' = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  rw [mem_deficiencySubspace_iff_adjoint hA,
    hB.adjoint_eq_of_le_of_deficiencySubspace_eq_bot hAB hA hc h] at hy
  obtain ⟨hy, hBy⟩ := hy
  exact hB.isFormalAdjoint.eq_zero_of_apply_eq_smul (x := ⟨y, hy⟩) (by simpa using hc') hBy

open scoped ComplexConjugate in
/-- **Deficiency spaces of an operator with a self-adjoint extension.** Let `B` be a self-adjoint
extension of a densely defined `A` and `c` a nonreal scalar. If `ker (A† - c) = 0`, then
`ker (A† - conj c) = 0`. So an operator whose deficiency spaces `ker (A† - c)` and
`ker (A† - conj c)` do not vanish together has no self-adjoint extension. -/
theorem _root_.IsSelfAdjoint.ker_subScalar_adjoint_conj_eq_bot {A B : H →ₗ.[𝕜] H}
    (hB : IsSelfAdjoint B) (hAB : A ≤ B) (hA : Dense (A.domain : Set H)) {c : 𝕜}
    (hc : RCLike.im c ≠ 0) (h : (A†.subScalar c).ker = ⊥) : (A†.subScalar (conj c)).ker = ⊥ := by
  -- The kernel of `A† - z` is the deficiency subspace `N_z(A)`.
  have hker (z : 𝕜) : (A†.subScalar z).ker = A.deficiencySubspace z :=
    Submodule.ext fun _ => mem_ker_subScalar_iff.trans (mem_deficiencySubspace_iff_adjoint hA).symm
  rw [hker] at h ⊢
  exact hB.deficiencySubspace_eq_bot_of_le_of_deficiencySubspace_eq_bot hAB hA hc h
    (by simpa using hc)

/-- **One vanishing deficiency subspace determines the closure.** Let `B` be a self-adjoint
extension of a densely defined `A` and `c` a nonreal scalar. If the deficiency subspace
`N_c(A) = ker (A† - c)` is zero, then the closure of `A` is `B`. -/
theorem _root_.IsSelfAdjoint.closure_eq_of_le_of_deficiencySubspace_eq_bot {A B : H →ₗ.[𝕜] H}
    (hB : IsSelfAdjoint B) (hAB : A ≤ B) (hA : Dense (A.domain : Set H)) {c : 𝕜}
    (hc : RCLike.im c ≠ 0) (h : A.deficiencySubspace c = ⊥) : A.closure = B := by
  rw [← adjoint_adjoint_eq_closure (hB.isClosed.isClosable.leIsClosable hAB) hA,
    hB.adjoint_eq_of_le_of_deficiencySubspace_eq_bot hAB hA hc h]
  exact isSelfAdjoint_def.mp hB

end LinearPMap
