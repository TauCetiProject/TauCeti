/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Public: `Subalgebra`, `Subalgebra.centralizer` and the lattice of subalgebras, together with
-- `IsMulCommutative` and `Module.finrank`, all occur in the statements below.
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
-- `Algebra.IsIntegral` occurs in the statement about units.
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
-- Non-public: used only inside the proofs. `Algebra.isMulCommutative_adjoin` comes with the lattice
-- import above; `Subalgebra.eq_of_le_of_finrank_le` turns an inclusion of subalgebras of equal
-- dimension into an equality, and `Submodule.finrank_le` bounds the dimension of a subalgebra by
-- that of the ambient algebra.
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
-- `Subalgebra.isMulCommutative_bot` supplies the commutative subalgebra `⊥` that starts the search
-- for one of maximal dimension.
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
-- `Algebra.span_setOf_isUnit_eq_top`: an integral algebra over an infinite field is spanned by its
-- units.
import TauCeti.Algebra.Algebra.Spectrum
-- `AlgHom.exists_units_apply_eq_of_isUnit`: units lift along homomorphisms from an integral
-- algebra.
import TauCeti.RingTheory.IntegralClosure.UnitLifting

/-!
# Commutative subalgebras of maximal dimension

Let `A` be a finite-dimensional algebra over a field `K`. Dimensions of subalgebras of `A` are
bounded by `finrank K A`, so among the commutative subalgebras there is one of largest dimension,
and such a subalgebra is its own centralizer: an element commuting with all of it generates,
together with it, a commutative subalgebra, which maximal dimension forces to be it again.

Neither of these two statements needs anything of `A` beyond finite-dimensionality. They become
interesting in a division algebra, where a commutative subalgebra of maximal dimension is a maximal
subfield
(`TauCeti.Algebra.exists_subalgebra_isField_isSeparable_finrank_eq_deg` in
`TauCeti/Algebra/CentralSimple/MaximalSubfield/Separable.lean`).

If `K` is infinite, then the units of an integral subalgebra which is its own centralizer are a
maximal commutative subgroup of the units, because they span the subalgebra. This fails over finite
fields: the units of `𝔽₂ × 𝔽₂`, embedded as the diagonal matrices in `M₂(𝔽₂)`, are trivial.

## Main results

* `TauCeti.exists_forall_finrank_le`: among the subalgebras of a finite-dimensional algebra
  satisfying a predicate, if there are any, one has maximal dimension.
* `TauCeti.exists_isMulCommutative_forall_finrank_le`: a finite-dimensional algebra has a
  commutative subalgebra of maximal dimension.
* `Subalgebra.pairwise_commute_insert_of_mem_centralizer`: adjoining to a commutative subalgebra an
  element of its centralizer gives a set of pairwise commuting elements.
* `Subalgebra.mem_of_finrank_adjoin_insert_le`: an element whose adjunction does not raise the
  dimension of a subalgebra already lies in it.
* `Subalgebra.centralizer_eq_self_of_forall_finrank_le`: a commutative subalgebra of maximal
  dimension among the commutative subalgebras containing it, in particular one of maximal
  dimension, is its own centralizer.
* `Subgroup.eq_range_unitsMap_of_centralizer_le`: over an infinite field, the units of an integral
  subalgebra which is its own centralizer are a maximal commutative subgroup of the units.

## Implementation notes

Commutativity of a subalgebra is Mathlib's `IsMulCommutative` on its coercion to a type, which is
what `Algebra.isMulCommutative_adjoin` produces, rather than a hand-rolled
`∀ x ∈ L, ∀ y ∈ L, x * y = y * x`; `setLike_mul_comm` is the lemma that reads the second off the
first.

The hypothesis of the centralizer theorem is maximality for inclusion among commutative
subalgebras, phrased as a dimension bound over the commutative subalgebras containing `L` (the two
are equivalent by `Subalgebra.eq_of_le_of_finrank_le`). The bound over all commutative subalgebras
produced by `TauCeti.exists_isMulCommutative_forall_finrank_le` implies it, and is the form that the
count in a central simple algebra consumes.
-/

public section

open Module

namespace Subalgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Adjoining to a commutative subalgebra an element of its centralizer gives a set of pairwise
commuting elements. -/
theorem pairwise_commute_insert_of_mem_centralizer (L : Subalgebra R A) [IsMulCommutative L]
    {x : A} (hx : x ∈ centralizer R (L : Set A)) : (insert x (L : Set A)).Pairwise Commute :=
  Set.Pairwise.insert_of_symm_of_refl (fun _ ha _ hb _ ↦ setLike_mul_comm ha hb)
    fun b hb ↦ ((mem_centralizer_iff R).1 hx b hb).symm

end Subalgebra

namespace TauCeti

variable (K A : Type*) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]

/-- **Among the subalgebras satisfying a predicate, one has maximal dimension**, provided that some
subalgebra satisfies it: dimensions of subalgebras are bounded by `finrank K A`. -/
theorem exists_forall_finrank_le (P : Subalgebra K A → Prop) (hP : ∃ M, P M) :
    ∃ L, P L ∧ ∀ M, P M → finrank K M ≤ finrank K L := by
  classical
  have hle (M : Subalgebra K A) : finrank K M ≤ finrank K A := Submodule.finrank_le M.toSubmodule
  obtain ⟨M₀, hM₀⟩ := hP
  obtain ⟨L, hL, hLn⟩ := Nat.findGreatest_spec (hle M₀)
    (P := fun n ↦ ∃ M, P M ∧ finrank K M = n) ⟨M₀, hM₀, rfl⟩
  exact ⟨L, hL, fun M hM ↦ hLn ▸ Nat.le_findGreatest (hle M) ⟨M, hM, rfl⟩⟩

/-- **A finite-dimensional algebra has a commutative subalgebra of maximal dimension.**

Maximality is in dimension over `K` and is stated as a bound on every commutative subalgebra of
`A`, not as maximality for inclusion.

No hypothesis beyond finite-dimensionality is needed; it is in a division algebra that such a
subalgebra becomes interesting
(`TauCeti.Algebra.exists_subalgebra_isField_isSeparable_finrank_eq_deg`). -/
theorem exists_isMulCommutative_forall_finrank_le :
    ∃ L : Subalgebra K A, IsMulCommutative L ∧
      ∀ M : Subalgebra K A, IsMulCommutative M → finrank K M ≤ finrank K L :=
  exists_forall_finrank_le K A (fun M ↦ IsMulCommutative M) ⟨⊥, inferInstance⟩

end TauCeti

namespace Subalgebra

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- An element whose adjunction to a subalgebra does not raise its dimension already lies in it. -/
theorem mem_of_finrank_adjoin_insert_le {L : Subalgebra K A} {x : A}
    [FiniteDimensional K (Algebra.adjoin K (insert x (L : Set A)))]
    (h : finrank K (Algebra.adjoin K (insert x (L : Set A))) ≤ finrank K L) : x ∈ L :=
  eq_of_le_of_finrank_le (fun _ ha ↦ Algebra.subset_adjoin (Set.mem_insert_of_mem _ ha)) h ▸
    Algebra.subset_adjoin (Set.mem_insert _ _)

variable [FiniteDimensional K A]

/-- **A commutative subalgebra of maximal dimension is its own centralizer.**

Maximality enters as the hypothesis `hmax`: no commutative subalgebra of `A` containing `L` has
larger dimension over `K`. The bound over all commutative subalgebras of `A` that
`TauCeti.exists_isMulCommutative_forall_finrank_le` produces implies it.

Nothing beyond finite-dimensionality is asked of `A`; it is in a division algebra that the
conclusion becomes the maximality of a subfield
(`TauCeti.Algebra.exists_subalgebra_isField_isSeparable_finrank_eq_deg`). -/
theorem centralizer_eq_self_of_forall_finrank_le (L : Subalgebra K A) [IsMulCommutative L]
    (hmax : ∀ M : Subalgebra K A, L ≤ M → IsMulCommutative M → finrank K M ≤ finrank K L) :
    centralizer K (L : Set A) = L :=
  le_antisymm
    (fun _ hx ↦ mem_of_finrank_adjoin_insert_le <| hmax _
      (fun _ ha ↦ Algebra.subset_adjoin (Set.mem_insert_of_mem _ ha))
      (Algebra.isMulCommutative_adjoin K (L.pairwise_commute_insert_of_mem_centralizer hx)))
    fun _ hy ↦ (mem_centralizer_iff K).2 fun _ hz ↦ setLike_mul_comm hz hy

end Subalgebra

/-- **The units of a self-centralizing commutative subalgebra are a maximal commutative group of
units.** Let `B` be an integral algebra over an infinite field, and let the range of the
homomorphism `f : B → A` be its own centralizer. A commutative subgroup of the units of `A` which
contains the image of the units of `B` is equal to it. -/
theorem Subgroup.eq_range_unitsMap_of_centralizer_le {K A B : Type*} [Field K] [Infinite K]
    [Ring A] [Algebra K A] [Ring B] [Algebra K B] [Algebra.IsIntegral K B] {f : B →ₐ[K] A}
    (hc : Subalgebra.centralizer K (Set.range f) ≤ f.range)
    (P : Subgroup Aˣ) [IsMulCommutative P] (hP : (Units.map (f : B →* A)).range ≤ P) :
    P = (Units.map (f : B →* A)).range := by
  refine le_antisymm (fun p hp ↦ ?_) hP
  -- An element of `P` commutes with the units of `B`, which span `B`.
  have hmem {q : Aˣ} (hq : q ∈ P) : ∃ b, f b = q := by
    refine hc ?_
    rintro _ ⟨b, rfl⟩
    suffices h : Commute (f b) q from h.eq
    have hb : b ∈ Submodule.span K {b : B | IsUnit b} :=
      Algebra.span_setOf_isUnit_eq_top K B ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem b hb =>
      simpa [commute_iff_eq] using congrArg Units.val (setLike_mul_comm (hP ⟨hb.unit, rfl⟩) hq)
    | zero => simp
    | add b b' _ _ h h' => rw [map_add]; exact h.add_left h'
    | smul c b _ h => rw [map_smul]; exact h.smul_left c
  obtain ⟨b, hb⟩ := hmem hp
  obtain ⟨u, hu⟩ :=
    f.exists_units_apply_eq_of_isUnit (Algebra.IsIntegral.isIntegral b) (hb ▸ p.isUnit)
  exact ⟨u, Units.ext (hu.trans hb)⟩

end
