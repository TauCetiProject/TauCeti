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

/-- The comultiplication sends each term of the total-degree filtration of `U` into the
corresponding term of the total-degree filtration of `U ⊗ U`, stated as the ideal containment
that defines the completed comultiplication `TauCeti.AlgFiltration.completedComul`. -/
theorem degreeFiltration_ideal_le_comap_comul (k : ℕ) :
    (𝓕).ideal k ≤ (((𝓕).tensorProduct R 𝓕).ideal k).comap (Bialgebra.comulAlgHom R U) :=
  fun _ ha => comul_mem_tensorProduct_ideal ℒ ha

/-- The counit of the enveloping algebra vanishes on the first term of the total-degree
filtration. -/
theorem counit_eq_zero_of_mem_degreeFiltration_one :
    ∀ a ∈ (𝓕).ideal 1, Coalgebra.counit (R := R) a = 0 := fun _ ha =>
  (HopfIdeal.mem_augmentation R U).mp (degreeFiltration_le_augmentation ℒ _ _ one_pos ha)

section Primitive

/-- An element of the completed enveloping algebra each of whose finite-order components is the
class of a Lie element is completed primitive. -/
theorem isCompletedPrimitive_of_forall_exists_ι {x : (𝓕).completion}
    (hx : ∀ k, ∃ y : L, Ideal.Quotient.mk ((𝓕).ideal (k + 1)) (ι y) = (𝓕).projection k x) :
    (𝓕).IsCompletedPrimitive R (degreeFiltration_ideal_le_comap_comul ℒ) x := by
  refine (AlgFiltration.isCompletedPrimitive_iff R 𝓕 _).mpr
    (((𝓕).tensorProduct R 𝓕).completion_ext fun k => ?_)
  obtain ⟨y, hy⟩ := hx k
  rw [map_add, AlgFiltration.projection_completedTensor_of_representatives R (a := 1) (b := ι y)
      (ha := by simp) (hb := hy),
    AlgFiltration.projection_completedTensor_of_representatives R (a := ι y) (b := 1) (ha := hy)
      (hb := by simp),
    AlgFiltration.projection_completedComul, ← hy, Ideal.quotient_map_mkₐ,
    Ideal.Quotient.mkₐ_eq_mk, ← map_add, Bialgebra.comulAlgHom_apply, comul_ι,
    add_comm (ι y ⊗ₜ[R] 1)]

/-- **Completed Friedrichs criterion.** Over a commutative rational algebra, an element of the
completed enveloping algebra is completed primitive exactly when each of its finite-order
components is the class of a Lie element. -/
theorem isCompletedPrimitive_iff_forall_exists_ι [Algebra ℚ R] {x : (𝓕).completion} :
    (𝓕).IsCompletedPrimitive R (degreeFiltration_ideal_le_comap_comul ℒ) x ↔
      ∀ k, ∃ y : L, Ideal.Quotient.mk ((𝓕).ideal (k + 1)) (ι y) = (𝓕).projection k x := by
  refine ⟨fun hx k => ?_, isCompletedPrimitive_of_forall_exists_ι ℒ⟩
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective ((𝓕).projection k x)
  have h := congrArg (((𝓕).tensorProduct R 𝓕).projection k)
    ((AlgFiltration.isCompletedPrimitive_iff R 𝓕 _).mp hx)
  rw [map_add, AlgFiltration.projection_completedTensor_of_representatives R (a := 1) (b := u)
      (ha := by simp) (hb := hu),
    AlgFiltration.projection_completedTensor_of_representatives R (a := u) (b := 1) (ha := hu)
      (hb := by simp),
    AlgFiltration.projection_completedComul, ← hu, Ideal.quotient_map_mkₐ,
    Ideal.Quotient.mkₐ_eq_mk, ← map_add, Ideal.Quotient.eq] at h
  obtain ⟨y, hy⟩ := exists_ι_sub_mem_of_comul_sub_mem ℒ (by simpa using h)
  exact ⟨y, (Ideal.Quotient.eq.mpr hy).trans hu⟩

end Primitive

section GroupLike

/-- For a grading in strictly positive degrees, Lie elements have filtration order one. -/
private theorem ι_mem_degreeFiltration_one_of_zero_eq_bot (hpos : ℒ 0 = ⊥) (y : L) :
    ι y ∈ (𝓕).ideal 1 :=
  ι_mem_degreeFiltration_one ℒ _ (fun n hn => by
    obtain rfl : n = 0 := by simpa using hn
    exact hpos) y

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
        (counit_eq_zero_of_mem_degreeFiltration_one ℒ) u ↔
      ∀ k, ∃ y : L, IsNilpotent.exp (Ideal.Quotient.mk ((𝓕).ideal (k + 1)) (ι y)) =
        (𝓕).projection k u := by
  -- The counit makes `R` a rational algebra, as it is a ring retraction of `U`.
  let _ : Algebra ℚ R := ((Bialgebra.counitAlgHom R U : U →+* R).comp (algebraMap ℚ U)).toAlgebra
  constructor
  · intro hu k
    have hker : ∀ a : U, Coalgebra.counit (R := R) a = 0 → a ∈ (𝓕).ideal 1 := fun a ha =>
      augmentation_le_degreeFiltration_one ℒ _ (fun n hn => by
        obtain rfl : n = 0 := by simpa using hn
        exact hpos) ((HopfIdeal.mem_augmentation R U).mpr ha)
    have hsub := hu.sub_one_mem hker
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
