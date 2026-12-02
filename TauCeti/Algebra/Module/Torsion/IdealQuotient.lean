/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.Index
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Torsion of `A ⧸ N` by an ideal and ideal quotients

Let `A` be an algebra over a commutative ring `R`, `N` an `R`-submodule of `A` and `I` an ideal of
`R`. The class of `x ∈ A` in `A ⧸ N` is killed by `I` exactly when `x a ∈ N` for every `a ∈ I`,
that is when `x` lies in the ideal quotient `N / I` (with `I` carried into `A` by `algebraMap`).
So the `I`-torsion of `A ⧸ N` is the image of `N / I`, and its size is the index of `N` in
`N / I`.

## Main results

* `Submodule.comap_mkQ_torsionBySet`: the classes in `A ⧸ N` killed by `I` are those of `N / I`.
* `Submodule.natCard_torsionBySet_quotient`: the `I`-torsion of `A ⧸ N` has `[N / I : N]`
  elements.
-/

public section

namespace Submodule

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **The `I`-torsion of `A ⧸ N`.** For an `R`-algebra `A`, a submodule `N` of `A` and an ideal
`I` of `R`, the class of `x` in `A ⧸ N` is killed by `I` exactly when `x` lies in the ideal
quotient `N / I`, with `I` carried into `A` by `algebraMap`. -/
theorem comap_mkQ_torsionBySet (N : Submodule R A) (I : Ideal R) :
    (torsionBySet R (A ⧸ N) I).comap N.mkQ = N / Submodule.map (Algebra.linearMap R A) I := by
  ext x
  rw [mem_comap, mkQ_apply, mem_torsionBySet_iff, mem_div_iff_forall_mul_mem]
  constructor
  · rintro h _ ⟨a, ha, rfl⟩
    rw [Algebra.linearMap_apply, mul_comm, ← Algebra.smul_def, ← Quotient.mk_eq_zero,
      Quotient.mk_smul]
    exact h ⟨a, ha⟩
  · rintro h ⟨a, ha⟩
    rw [← Quotient.mk_smul, Quotient.mk_eq_zero, Algebra.smul_def, mul_comm]
    exact h _ ⟨a, ha, rfl⟩

/-- **The size of the `I`-torsion of `A ⧸ N`**: for an `R`-algebra `A`, a submodule `N` of `A`
and an ideal `I` of `R`, it is the index of `N` in the ideal quotient `N / I`. -/
theorem natCard_torsionBySet_quotient (N : Submodule R A) (I : Ideal R) :
    Nat.card (torsionBySet R (A ⧸ N) I) =
      N.toAddSubgroup.relIndex (N / Submodule.map (Algebra.linearMap R A) I).toAddSubgroup := by
  have hP := comap_mkQ_torsionBySet N I
  set P := N / Submodule.map (Algebra.linearMap R A) I
  -- the torsion is the image of `P` in `A ⧸ N`, that is `P ⧸ (N ∩ P)`
  have hrange : LinearMap.range (N.mkQ ∘ₗ P.subtype) = torsionBySet R (A ⧸ N) I := by
    rw [LinearMap.range_comp, range_subtype, ← hP, map_comap_eq_of_surjective N.mkQ_surjective]
  have hker : LinearMap.ker (N.mkQ ∘ₗ P.subtype) = N.comap P.subtype := by
    rw [LinearMap.ker_comp, ker_mkQ]
  rw [← hrange, ← Nat.card_congr (N.mkQ ∘ₗ P.subtype).quotKerEquivRange.toEquiv, hker,
    ← cardQuot_apply, cardQuot_eq_relIndex_map_subtype, map_comap_subtype]
  -- `(P ⊓ N).toAddSubgroup` is `P.toAddSubgroup ⊓ N.toAddSubgroup` by definition
  exact AddSubgroup.inf_relIndex_left (H := P.toAddSubgroup) (K := N.toAddSubgroup)

end Submodule
