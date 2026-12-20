/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.BCH
public import TauCeti.RingTheory.FilteredAlgebra.Bialgebra

/-!
# Completed primitive and group-like elements of a graded enveloping algebra

Let `L` be a Lie algebra graded by `ℕ` over a commutative ring `R`, and let `Û` be the completion
of its enveloping algebra `U` along the total-degree filtration `F`. The comultiplication of `U`
preserves filtration orders (`TauCeti.UniversalEnvelopingAlgebra.comul_mem_tensorProduct_ideal`)
and the counit vanishes on `F 1`, so `Û` carries the completed comultiplication and counit of
`TauCeti.RingTheory.FilteredAlgebra.Bialgebra`, and with them completed primitive and group-like
elements.

For integer-valued degrees with nonnegative support, coarsening gives the corresponding
completed primitive criterion.

Over a commutative rational algebra this file identifies these elements levelwise with Lie
elements. An element `x` of `Û` is completed primitive exactly when each of its finite-order
components is the class of a Lie element
(`TauCeti.UniversalEnvelopingAlgebra.isCompletedPrimitive_iff_forall_exists_ι`); this is the
completed form of Friedrichs' criterion. For a grading in strictly positive degrees, `u` is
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
  (ℒ : ℕ → Submodule R L) [GradedLieAlgebra ℒ]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L
local notation "ι" => _root_.UniversalEnvelopingAlgebra.ι R
local notation "𝓕" => degreeFiltration ℒ (Nat.castAddMonoidHom ℤ)
  (fun _ hn => absurd hn (by simp))

section Comul

variable {Γ : Type*} [AddCommMonoid Γ] [DecidableEq Γ]
  (ℒ : Γ → Submodule R L) (d : Γ →+ ℤ) [GradedLieAlgebra ℒ]
  (hneg : ∀ n, d n < 0 → ℒ n = ⊥)

open _root_.UniversalEnvelopingAlgebra

local notation "Fd" => degreeFiltration ℒ d hneg

/-- An element of the completed enveloping algebra each of whose finite-order components is the
class of a Lie element is completed primitive. -/
theorem isCompletedPrimitive_of_forall_exists_ι_of_nonneg {x : (Fd).completion}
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
theorem isCompletedPrimitive_iff_forall_exists_ι_of_nonneg [Algebra ℚ R] {x : (Fd).completion} :
    (Fd).IsCompletedPrimitive R (degreeFiltration_ideal_le_comap_comul_of_nonneg ℒ d hneg) x ↔
      ∀ k, ∃ y : L, Ideal.Quotient.mk ((Fd).ideal (k + 1)) (ι y) = (Fd).projection k x := by
  refine ⟨fun hx k => ?_, isCompletedPrimitive_of_forall_exists_ι_of_nonneg ℒ d hneg⟩
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective ((Fd).projection k x)
  obtain ⟨y, hy⟩ := exists_ι_sub_mem_of_comul_sub_mem_of_nonneg ℒ d hneg
    ((AlgFiltration.isCompletedPrimitive_iff_forall_comul_sub_mem R Fd _).mp hx k u hu)
  exact ⟨y, (Ideal.Quotient.eq.mpr hy).trans hu⟩

/-- A completed group-like element for a strictly positive grading is one modulo the
first completion ideal. -/
theorem sub_one_mem_completionIdeal_one_of_isCompletedGroupLike
    (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥) {u : (Fd).completion}
    (hu : (Fd).IsCompletedGroupLike R (degreeFiltration_ideal_le_comap_comul_of_nonneg ℒ d hneg)
      (counit_eq_zero_of_mem_degreeFiltration_one ℒ d hneg) u) :
    u - 1 ∈ (Fd).completionIdeal 1 :=
  hu.sub_one_mem fun _ => mem_degreeFiltration_one_of_counit_eq_zero ℒ d hpos

/-- The underlying element of a completed group-like unit belongs to the domain of the
completed logarithm. -/
theorem sub_one_mem_completionIdeal_one_of_mem_completedGroupLikeSubgroup
    (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥)
    (u : AlgFiltration.completedGroupLikeSubgroup R (Fd)
      (degreeFiltration_ideal_le_comap_comul_of_nonneg ℒ d hneg)
      (counit_eq_zero_of_mem_degreeFiltration_one ℒ d hneg)) :
    (u.val : (Fd).completion) - 1 ∈ (Fd).completionIdeal 1 :=
  sub_one_mem_completionIdeal_one_of_isCompletedGroupLike ℒ d hneg hpos
    ((AlgFiltration.mem_completedGroupLikeSubgroup R (Fd) _ _).mp u.property)

end Comul

section Primitive

/-- An element of the completed enveloping algebra each of whose finite-order components is the
class of a Lie element is completed primitive. -/
theorem isCompletedPrimitive_of_forall_exists_ι {x : (𝓕).completion}
    (hx : ∀ k, ∃ y : L, Ideal.Quotient.mk ((𝓕).ideal (k + 1)) (ι y) = (𝓕).projection k x) :
    (𝓕).IsCompletedPrimitive R (degreeFiltration_ideal_le_comap_comul ℒ) x :=
  isCompletedPrimitive_of_forall_exists_ι_of_nonneg ℒ (Nat.castAddMonoidHom ℤ)
    (fun _ hn => absurd hn (by simp)) hx

/-- **Completed Friedrichs criterion.** Over a commutative rational algebra, an element of the
completed enveloping algebra is completed primitive exactly when each of its finite-order
components is the class of a Lie element. -/
theorem isCompletedPrimitive_iff_forall_exists_ι [Algebra ℚ R] {x : (𝓕).completion} :
    (𝓕).IsCompletedPrimitive R (degreeFiltration_ideal_le_comap_comul ℒ) x ↔
      ∀ k, ∃ y : L, Ideal.Quotient.mk ((𝓕).ideal (k + 1)) (ι y) = (𝓕).projection k x := by
  exact isCompletedPrimitive_iff_forall_exists_ι_of_nonneg ℒ (Nat.castAddMonoidHom ℤ)
    (fun _ hn => absurd hn (by simp))

end Primitive

section GroupLike

omit [GradedLieAlgebra ℒ] in
/-- A grading in strictly positive degrees vanishes in every degree of nonpositive cast. -/
private theorem eq_bot_of_natCast_nonpos (hpos : ℒ 0 = ⊥) :
    ∀ n, Nat.castAddMonoidHom ℤ n ≤ 0 → ℒ n = ⊥ := fun n hn => by
  obtain rfl : n = 0 := by simpa using hn
  exact hpos

/-- For a grading in strictly positive degrees, Lie elements have filtration order one. -/
private theorem ι_mem_degreeFiltration_one_of_zero_eq_bot (hpos : ℒ 0 = ⊥) (y : L) :
    ι y ∈ (𝓕).ideal 1 :=
  ι_mem_degreeFiltration_one ℒ _ (eq_bot_of_natCast_nonpos ℒ hpos) y

/-- For a grading in strictly positive degrees, classes of Lie elements are nilpotent in every
finite-order quotient. -/
private theorem isNilpotent_mk_ι_degreeFiltration (hpos : ℒ 0 = ⊥) (k : ℕ) (y : L) :
    IsNilpotent (Ideal.Quotient.mk ((𝓕).ideal (k + 1)) (ι y)) := by
  simpa using (𝓕).isNilpotent_projection (((𝓕).toCompletion_mem_completionIdeal_iff 1 _).mpr
    (ι_mem_degreeFiltration_one_of_zero_eq_bot ℒ hpos y)) k

variable [Algebra ℚ (_root_.UniversalEnvelopingAlgebra R L)]

/-- For a rational enveloping algebra and a grading in strictly positive degrees, an element
of the completed enveloping algebra is completed group-like exactly when each of its finite-order
components is the exponential of the class of a Lie element. -/
theorem isCompletedGroupLike_iff_forall_exists_exp_ι (hpos : ℒ 0 = ⊥) {u : (𝓕).completion} :
    (𝓕).IsCompletedGroupLike R (degreeFiltration_ideal_le_comap_comul ℒ)
        (counit_eq_zero_of_mem_degreeFiltration_one ℒ _ _) u ↔
      ∀ k, ∃ y : L, IsNilpotent.exp (Ideal.Quotient.mk ((𝓕).ideal (k + 1)) (ι y)) =
        (𝓕).projection k u := by
  -- The counit makes `R` a rational algebra, as it is a ring retraction of `U`.
  let _ : Algebra ℚ R := Bialgebra.algebraRatOfCounit R U
  constructor
  · intro hu k
    have hsub := sub_one_mem_completionIdeal_one_of_isCompletedGroupLike ℒ _ _
      (eq_bot_of_natCast_nonpos ℒ hpos) hu
    obtain ⟨y, hy⟩ := (isCompletedPrimitive_iff_forall_exists_ι ℒ).mp
      ((AlgFiltration.isCompletedPrimitive_completedLog_iff R _ _ _ ⟨u, hsub⟩).mpr hu) k
    refine ⟨y, ?_⟩
    rw [hy, ← AlgFiltration.projection_completedExp _ ⟨_, (𝓕).completedLog_mem ⟨u, hsub⟩⟩,
      AlgFiltration.completedExp_completedLog]
  · intro hu
    -- The order-zero component of `u` is `exp 0 = 1`, so `u` is congruent to one.
    have hsub : u - 1 ∈ (𝓕).completionIdeal 1 := by
      obtain ⟨y, hy⟩ := hu 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (ι_mem_degreeFiltration_one_of_zero_eq_bot ℒ hpos y),
        IsNilpotent.exp_zero] at hy
      rw [AlgFiltration.completionIdeal_succ, RingHom.mem_ker, map_sub, ← hy, map_one, sub_self]
    -- Its logarithm has the Lie classes as components, hence is completed primitive.
    refine (AlgFiltration.isCompletedPrimitive_completedLog_iff R _ _ _ ⟨u, hsub⟩).mp
      (isCompletedPrimitive_of_forall_exists_ι ℒ fun k => ?_)
    obtain ⟨y, hy⟩ := hu k
    exact ⟨y, by rw [AlgFiltration.projection_completedLog, ← hy,
      IsNilpotent.log_exp (isNilpotent_mk_ι_degreeFiltration ℒ hpos k y)]⟩

end GroupLike

end TauCeti.UniversalEnvelopingAlgebra
