/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Rat
public import TauCeti.Algebra.Lie.UniversalEnveloping.BCH
public import TauCeti.RingTheory.FilteredAlgebra.Bialgebra

/-!
# Completed primitive and group-like elements of a graded enveloping algebra
Let `ℒ` grade a Lie algebra over a commutative ring `R`, with integer degrees `d` and
nonnegative support `hneg`. Complete its enveloping algebra along `degreeFiltration ℒ d hneg`.
The comultiplication respects this filtration
(`degreeFiltration_ideal_le_comap_comul_of_nonneg`), so the completion `Û` has a notion of
primitive element. For an ℕ-grading take `d = Nat.castAddMonoidHom ℤ`.

For strictly positive support `hpos`, a completed group-like element `u` satisfies
`u - 1 ∈ (degreeFiltration ℒ d (fun n hn ↦ hpos n hn.le)).completionIdeal 1`
(`sub_one_mem_completionIdeal_one_of_mem_completedGroupLikeSubgroup`). This membership
allows us to take the completed logarithm of `u`.

Over a commutative rational algebra this file identifies primitive elements levelwise with Lie
elements. An element `x` of `Û` is completed primitive exactly when each of its finite-order
components is the class of a Lie element
(`isCompletedPrimitive_iff_forall_exists_ι`); this is the
completed form of Friedrichs' criterion. For a strictly positive grading, `u` is
completed group-like exactly when each finite-order component of `u` is the exponential of the
class of a Lie element
(`TauCeti.UniversalEnvelopingAlgebra.isCompletedGroupLike_iff_forall_exists_exp_ι`). These are the
truncated forms of the description of the completed Lie algebra as the primitive elements, and of
its exponential group as the group-like elements, of the completed enveloping algebra.

## References

* K. O. Friedrichs, *Mathematical aspects of the quantum theory of fields V*, Comm. Pure Appl.
  Math. 6 (1953).
* D. Quillen, *Rational homotopy theory*, Ann. of Math. 90 (1969), Appendix A.
* C. Reutenauer, *Free Lie Algebras*, Oxford University Press (1993), §3.1.
-/

public section

open scoped TensorProduct

namespace TauCeti.UniversalEnvelopingAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L
local notation "ι" => _root_.UniversalEnvelopingAlgebra.ι R

section Comul

variable {Γ : Type*} [AddCommMonoid Γ] [DecidableEq Γ]
  (ℒ : Γ → Submodule R L) (d : Γ →+ ℤ) [GradedLieAlgebra ℒ]

open _root_.UniversalEnvelopingAlgebra

section Nonnegative

variable (hneg : ∀ n, d n < 0 → ℒ n = ⊥)

local notation "Fd" => degreeFiltration ℒ d hneg

/-- An element of the completed enveloping algebra each of whose finite-order components is the
class of a Lie element is completed primitive. -/
theorem isCompletedPrimitive_of_forall_exists_ι {x : (Fd).completion}
    (hx : ∀ k, ∃ y : L, Ideal.Quotient.mk ((Fd).ideal (k + 1)) (ι y) = (Fd).projection k x) :
    (Fd).IsCompletedPrimitive R (degreeFiltration_ideal_le_comap_comul_of_nonneg ℒ d hneg) x :=
  (AlgFiltration.isCompletedPrimitive_iff R Fd _).mpr
    (((Fd).tensorProduct R Fd).completion_ext fun k => by
      obtain ⟨y, hy⟩ := hx k
      refine ((Fd).projection_completedComul_eq_iff R _ hy).mpr ?_
      rw [comul_ι, add_comm (ι y ⊗ₜ[R] 1), sub_self]
      exact Ideal.zero_mem _)

/-- **Completed Friedrichs criterion.** Over a commutative rational algebra, an element of the
completed enveloping algebra is completed primitive exactly when each of its finite-order
components is the class of a Lie element. -/
theorem isCompletedPrimitive_iff_forall_exists_ι [Algebra ℚ R] {x : (Fd).completion} :
    (Fd).IsCompletedPrimitive R (degreeFiltration_ideal_le_comap_comul_of_nonneg ℒ d hneg) x ↔
      ∀ k, ∃ y : L, Ideal.Quotient.mk ((Fd).ideal (k + 1)) (ι y) = (Fd).projection k x := by
  refine ⟨fun hx k => ?_, isCompletedPrimitive_of_forall_exists_ι ℒ d hneg⟩
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective ((Fd).projection k x)
  obtain ⟨y, hy⟩ := exists_ι_sub_mem_of_comul_sub_mem_of_nonneg ℒ d hneg
    ((AlgFiltration.isCompletedPrimitive_iff_forall_comul_sub_mem R Fd _).mp hx k u hu)
  exact ⟨y, (Ideal.Quotient.eq.mpr hy).trans hu⟩

end Nonnegative

variable (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥)

local notation "hneg" => (fun n hn => hpos n hn.le)
local notation "Fd" => degreeFiltration ℒ d hneg

/-- The underlying element of a completed group-like unit belongs to the domain of the
completed logarithm. -/
theorem sub_one_mem_completionIdeal_one_of_mem_completedGroupLikeSubgroup
    (u : AlgFiltration.completedGroupLikeSubgroup R (Fd)
      (degreeFiltration_ideal_le_comap_comul_of_nonneg ℒ d hneg)
      (counit_eq_zero_of_mem_degreeFiltration_one ℒ d hneg)) :
    (u.val : (Fd).completion) - 1 ∈ (Fd).completionIdeal 1 :=
  ((AlgFiltration.mem_completedGroupLikeSubgroup R (Fd) _ _).mp u.property).sub_one_mem
    fun _ => mem_degreeFiltration_one_of_counit_eq_zero ℒ d hpos
/-- For a strictly positive grading, classes of Lie elements are nilpotent in every
finite-order quotient. -/
private theorem isNilpotent_mk_ι_degreeFiltration
    (k : ℕ) (y : L) :
    IsNilpotent (Ideal.Quotient.mk ((Fd).ideal (k + 1)) (ι y)) := by
  simpa using (Fd).isNilpotent_projection (((Fd).toCompletion_mem_completionIdeal_iff 1 _).mpr
    (ι_mem_degreeFiltration_one ℒ d hpos y)) k

variable [Algebra ℚ (_root_.UniversalEnvelopingAlgebra R L)]

/-- For a rational enveloping algebra and a grading in strictly positive degrees, an element
of the completed enveloping algebra is completed group-like exactly when each of its finite-order
components is the exponential of the class of a Lie element. -/
theorem isCompletedGroupLike_iff_forall_exists_exp_ι
    {u : (Fd).completion} :
    (Fd).IsCompletedGroupLike R (degreeFiltration_ideal_le_comap_comul_of_nonneg ℒ d hneg)
        (counit_eq_zero_of_mem_degreeFiltration_one ℒ d hneg) u ↔
      ∀ k, ∃ y : L, IsNilpotent.exp (Ideal.Quotient.mk ((Fd).ideal (k + 1)) (ι y)) =
        (Fd).projection k u := by
  -- The counit makes `R` a rational algebra, as it is a ring retraction of `U`.
  let _ : Algebra ℚ R := TauCeti.Bialgebra.algebraRatOfCounit R U
  constructor
  · intro hu k
    have hsub := hu.sub_one_mem fun _ => mem_degreeFiltration_one_of_counit_eq_zero ℒ d hpos
    obtain ⟨y, hy⟩ := (isCompletedPrimitive_iff_forall_exists_ι ℒ
      d hneg).mp
      ((AlgFiltration.isCompletedPrimitive_completedLog_iff R _ _ _ ⟨u, hsub⟩).mpr hu) k
    refine ⟨y, ?_⟩
    rw [hy, ← AlgFiltration.projection_completedExp _ ⟨_, (Fd).completedLog_mem ⟨u, hsub⟩⟩,
      AlgFiltration.completedExp_completedLog]
  · intro hu
    -- The order-zero component of `u` is `exp 0 = 1`, so `u` is congruent to one.
    have hsub : u - 1 ∈ (Fd).completionIdeal 1 := by
      obtain ⟨y, hy⟩ := hu 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (ι_mem_degreeFiltration_one ℒ d hpos y),
        IsNilpotent.exp_zero] at hy
      rw [AlgFiltration.completionIdeal_succ, RingHom.mem_ker, map_sub, ← hy, map_one, sub_self]
    -- Its logarithm has the Lie classes as components, hence is completed primitive.
    refine (AlgFiltration.isCompletedPrimitive_completedLog_iff R _ _ _ ⟨u, hsub⟩).mp
      (isCompletedPrimitive_of_forall_exists_ι ℒ d
        hneg fun k => ?_)
    obtain ⟨y, hy⟩ := hu k
    exact ⟨y, by rw [AlgFiltration.projection_completedLog, ← hy,
      IsNilpotent.log_exp (isNilpotent_mk_ι_degreeFiltration ℒ d hpos k y)]⟩

end Comul

end TauCeti.UniversalEnvelopingAlgebra
