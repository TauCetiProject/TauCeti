/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.PRegularClasses
import TauCeti.Algebra.MonoidAlgebra.LocalRing
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Examples of the `p`-power commutator subspace of a group algebra

Examples of the count `TauCeti.finrank_quotient_pPowerCommutatorSubmodule_monoidAlgebra` for
`C_p = Multiplicative (ZMod p)` over any field `k` of characteristic `p`:

* the only `p`-regular class of `C_p` is the class of `1`, so `k[C_p] / T(k[C_p])` is
  one-dimensional;
* `k[C_p]` is commutative, so its commutator submodule is zero and `k[C_p] / [A, A]` has dimension
  `p`: the `p`-power commutator subspace is much larger than `[A, A]`, and the count is not the
  number of conjugacy classes.
* `k[C_p]` has exactly one simple module up to isomorphism, the trivial module
  `k[C_p] ⧸ ker ε` of the augmentation `ε`, matching the single `p`-regular class: `k[C_p]` is a
  local ring.
-/

public section

namespace TauCeti.PRegularClassesExamples

open Module

variable (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] [CharP k p]

/-- The only `p`-regular conjugacy class of `C_p` is the class of `1`. -/
theorem pRegularConjClasses_multiplicative_zmod :
    pRegularConjClasses p (Multiplicative (ZMod p)) = {ConjClasses.mk 1} := by
  ext c
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  rw [mk_mem_pRegularConjClasses_iff, Set.mem_singleton_iff, ConjClasses.mk_eq_mk_iff_isConj,
    isConj_one_left]
  constructor
  · intro h
    have hdvd : orderOf g ∣ p := by
      simpa [Nat.card_zmod] using orderOf_dvd_natCard g
    rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h1 | h1
    · exact orderOf_eq_one_iff.1 h1
    · rw [h1, Nat.coprime_self] at h
      exact absurd h hp.out.one_lt.ne'
  · rintro rfl
    simp

/-- `C_p` has exactly one `p`-regular conjugacy class. -/
theorem card_pRegularConjClasses_multiplicative_zmod :
    Nat.card (pRegularConjClasses p (Multiplicative (ZMod p))) = 1 := by
  rw [pRegularConjClasses_multiplicative_zmod, Nat.card_unique]

/-- Over a field of characteristic `p`, the quotient of `k[C_p]` by its `p`-power commutator
subspace is one-dimensional. -/
theorem finrank_quotient_pPowerCommutatorSubmodule_multiplicative_zmod :
    finrank k (MonoidAlgebra k (Multiplicative (ZMod p)) ⧸
      pPowerCommutatorSubmodule p k (MonoidAlgebra k (Multiplicative (ZMod p)))) = 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [finrank_quotient_pPowerCommutatorSubmodule_monoidAlgebra,
    card_pRegularConjClasses_multiplicative_zmod]

omit [CharP k p] in
/-- The commutator submodule of the commutative algebra `k[C_p]` is zero, so the quotient by it
has dimension `p`. -/
theorem finrank_quotient_commutatorSubmodule_multiplicative_zmod :
    finrank k (MonoidAlgebra k (Multiplicative (ZMod p)) ⧸
      commutatorSubmodule k (MonoidAlgebra k (Multiplicative (ZMod p)))) = p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hbot : commutatorSubmodule k (MonoidAlgebra k (Multiplicative (ZMod p))) = ⊥ :=
    le_bot_iff.1 (commutatorSubmodule_le_iff.2 fun x y ↦ by simp [mul_comm x y])
  rw [(Submodule.quotEquivOfEqBot _ hbot).finrank_eq,
    (MonoidAlgebra.coeffLinearEquiv k).finrank_eq, finrank_finsupp_self,
    Fintype.card_multiplicative, ZMod.card]

/-- The trivial `k[C_p]`-module `k[C_p] ⧸ ker ε`, the quotient by the kernel of the
augmentation. -/
noncomputable abbrev trivialQuotient : Type _ :=
  MonoidAlgebra k (Multiplicative (ZMod p)) ⧸
    RingHom.ker (MonoidAlgebra.augmentation k (Multiplicative (ZMod p)))

omit [CharP k p] in
private theorem isMaximal_ker_augmentation :
    (RingHom.ker (MonoidAlgebra.augmentation k (Multiplicative (ZMod p)))).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun a ↦
    ⟨MonoidAlgebra.single 1 a, MonoidAlgebra.augmentation_single _ _ _⟩

omit [CharP k p] in
/-- **The trivial `k[C_p]`-module is simple.** -/
theorem isSimpleModule_trivialQuotient :
    IsSimpleModule (MonoidAlgebra k (Multiplicative (ZMod p))) (trivialQuotient p k) :=
  isSimpleModule_iff_quot_maximal.2 ⟨_, isMaximal_ker_augmentation p k, ⟨LinearEquiv.refl _ _⟩⟩

/-- **`k[C_p]` has a single simple module**, matching its single `p`-regular class
(`card_pRegularConjClasses_multiplicative_zmod`): over a field of characteristic `p`, every simple
`k[C_p]`-module is isomorphic to the trivial module, since `k[C_p]` is a local ring. -/
theorem nonempty_linearEquiv_trivialQuotient (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra k (Multiplicative (ZMod p))) M]
    [IsSimpleModule (MonoidAlgebra k (Multiplicative (ZMod p))) M] :
    Nonempty (M ≃ₗ[MonoidAlgebra k (Multiplicative (ZMod p))] trivialQuotient p k) := by
  have hpG : IsPGroup p (Multiplicative (ZMod p)) :=
    IsPGroup.of_card (n := 1) (by simp)
  have : IsLocalRing (MonoidAlgebra k (Multiplicative (ZMod p))) :=
    TauCeti.MonoidAlgebra.isLocalRing_of_isPGroup (by simp) hpG
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 ‹_›
  have hIJ : I = RingHom.ker (MonoidAlgebra.augmentation k (Multiplicative (ZMod p))) :=
    (IsLocalRing.eq_maximalIdeal hI).trans
      (IsLocalRing.eq_maximalIdeal (isMaximal_ker_augmentation p k)).symm
  exact ⟨e.trans (Submodule.quotEquivOfEq _ _ hIJ)⟩

end TauCeti.PRegularClassesExamples
