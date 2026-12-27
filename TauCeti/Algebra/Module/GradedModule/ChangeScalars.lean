/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.Algebra.DirectSum.Internal

/-!
# Changing the scalars of an internal grading

Whether a family of submodules is an internal grading depends only on their underlying additive
submonoids. So an internal grading by `R`-submodules is one by `S`-submodules when `S` acts
through `R` (`TauCeti.InternalGrading.restrictScalars`), and an internal grading by
`S`-submodules whose pieces are stable under a second ring `R` is one by `R`-submodules
(`TauCeti.InternalGrading.ofSMulMem`). In both cases the pieces have the same elements.
Likewise, a decomposition by submodules is one by additive subgroups
(`DirectSum.Decomposition.instToAddSubgroup`).

A typical use passes through `ℤ`: a construction available only for additive groups, such as
the grading of a tensor product balanced over a ring, gives a grading by additive subgroups, which
`ofSMulMem` upgrades to `R`-submodules once each piece is checked to be `R`-stable.
-/

public section

namespace TauCeti.InternalGrading

variable {R S M ι : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M] [Module S M]
  [DecidableEq ι]

/-- An internal grading by `R`-submodules, viewed as an internal grading by `S`-submodules when
`S` acts through `R`: the pieces have the same elements. -/
noncomputable def restrictScalars (S : Type*) [Semiring S] [Module S M] [SMul S R]
    [IsScalarTower S R M] (G : InternalGrading R M ι) : InternalGrading S M ι where
  piece p := (G.piece p).restrictScalars S
  isInternal := DirectSum.isInternal_comap G.piece _ (AddMonoidHom.id M) Function.injective_id
    (fun _ _ ↦ Iff.rfl) fun _ _ ↦ ⟨_, rfl⟩

@[simp]
theorem mem_restrictScalars_piece [SMul S R] [IsScalarTower S R M] (G : InternalGrading R M ι)
    {p : ι} {x : M} : x ∈ (G.restrictScalars S).piece p ↔ x ∈ G.piece p :=
  Iff.rfl

/-- An internal grading by `S`-submodules whose pieces are closed under the action of `R` is an
internal grading by `R`-submodules with the same pieces. -/
noncomputable def ofSMulMem (G : InternalGrading S M ι)
    (h : ∀ p (r : R) {x : M}, x ∈ G.piece p → r • x ∈ G.piece p) : InternalGrading R M ι where
  piece p :=
    { carrier := G.piece p
      add_mem' := (G.piece p).add_mem
      zero_mem' := (G.piece p).zero_mem
      smul_mem' := h p }
  isInternal := DirectSum.isInternal_comap G.piece _ (AddMonoidHom.id M) Function.injective_id
    (fun _ _ ↦ Iff.rfl) fun _ _ ↦ ⟨_, rfl⟩

@[simp]
theorem mem_ofSMulMem_piece (G : InternalGrading S M ι)
    (h : ∀ p (r : R) {x : M}, x ∈ G.piece p → r • x ∈ G.piece p) {p : ι} {x : M} :
    x ∈ (G.ofSMulMem h).piece p ↔ x ∈ G.piece p :=
  Iff.rfl

end TauCeti.InternalGrading

/-- If a module is decomposed by submodules, it is decomposed by their underlying additive
subgroups. -/
@[no_expose] noncomputable instance DirectSum.Decomposition.instToAddSubgroup {R M ι : Type*}
    [Ring R] [AddCommGroup M] [Module R M] [DecidableEq ι] (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] : DirectSum.Decomposition fun i ↦ (ℳ i).toAddSubgroup :=
  TauCeti.DirectSum.Decomposition.restrict ℳ _ (AddMonoidHom.id M) Function.injective_id
    (fun _ _ ↦ Iff.rfl) fun _ _ ↦ ⟨_, rfl⟩
