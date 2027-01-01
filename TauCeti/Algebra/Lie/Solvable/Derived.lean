/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.LieTheorem
public import Mathlib.Algebra.Lie.TraceForm
public import TauCeti.Algebra.Lie.Nilradical
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.LowerCentralSeries
import TauCeti.Algebra.Lie.NilpotentExtension
import TauCeti.Algebra.Lie.Solvable.NilpotentAction
import TauCeti.Algebra.Lie.TraceForm
import TauCeti.Algebra.Lie.Weights.Basic
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# The derived algebra of a solvable Lie algebra

Throughout, the base field has characteristic zero.

The derived algebra of a solvable Lie algebra acts nilpotently on any finite-dimensional module. In
particular the derived algebra of a finite-dimensional solvable Lie algebra is nilpotent and lies in
its nilradical. This is the structural input for controlling images of derivations by adjoining a
derivation as a new Lie algebra element. The first statement is the case of the top ideal in
`LieIdeal.isNilpotent_toEnd_of_mem_lie_solvable`.

By Engel's theorem, every nonzero finite-dimensional module therefore has a nonzero vector that the
derived algebra kills. This is the part of Lie's theorem that holds over a field that is not
algebraically closed.

In the other direction, let `U` be a solvable Lie algebra acting triangularizably on a
finite-dimensional space `V`, for instance if the field is algebraically closed. By Lie's theorem
`V` has a full flag of `U`-submodules. If a Lie algebra `L` acting on `V` stabilizes every
`U`-submodule, then the derived algebra of `L` acts nilpotently, and `L` is solvable if it acts
faithfully.

Let `x` be an element of a solvable Lie algebra which acts nilpotently on a finite-dimensional
representation. Together with the derived algebra it spans an ideal acting nilpotently. Hence `x` is
orthogonal to the whole Lie algebra for the trace form. On an infinite-dimensional representation
the trace form vanishes, because traces are zero by convention.

## Main results

* `TauCeti.isNilpotent_derivedSeries_of_isSolvable`: the derived algebra of a solvable Lie algebra
  acts nilpotently on every finite-dimensional module.
* `TauCeti.exists_ne_zero_forall_lie_lie_eq_zero`: a nonzero finite-dimensional module over a
  solvable Lie algebra has a nonzero vector that all brackets kill.
* `TauCeti.derivedSeries_le_nilradical_of_isSolvable`: the derived algebra of a finite-dimensional
  solvable Lie algebra is contained in the nilradical.
* `TauCeti.isNilpotent_derivedSeries_of_forall_lie_mem`: if `L` stabilizes every `U`-submodule of a
  finite-dimensional triangularizable module over a solvable Lie algebra `U`, then its derived
  algebra acts nilpotently.
* `TauCeti.isSolvable_of_forall_lie_mem`: if moreover `L` acts faithfully, then it is solvable.
* `IsNilpotent.traceForm_eq_zero_of_isSolvable`: an element acting nilpotently is
  orthogonal to a solvable Lie algebra for the trace form.

## References

* N. Jacobson, *Lie Algebras*, Interscience (1962), Chapter II, Lie's theorem and its corollaries.
-/

public section

open LieAlgebra LieModule

namespace TauCeti

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In characteristic zero, the derived algebra of a solvable Lie algebra acts nilpotently
on any finite-dimensional module, over the original field. -/
theorem isNilpotent_derivedSeries_of_isSolvable [IsSolvable L]
    (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] : LieModule.IsNilpotent (derivedSeries K L 1) M := by
  rw [LieModule.isNilpotent_iff_forall' (R := K)]
  intro ⟨x, hx⟩
  -- The restricted action is the ambient action of the underlying element.
  have haction : toEnd K (derivedSeries K L 1) M ⟨x, hx⟩ = toEnd K L M x := rfl
  rw [haction]
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero] at hx
  exact LieIdeal.isNilpotent_toEnd_of_mem_lie_solvable (⊤ : LieIdeal K L) M hx

variable (K L) in
/-- **Lie's theorem over an arbitrary field of characteristic zero.** A nonzero finite-dimensional
module over a solvable Lie algebra has a nonzero vector that all brackets kill. -/
theorem exists_ne_zero_forall_lie_lie_eq_zero [IsSolvable L]
    (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] [Nontrivial M] : ∃ m : M, m ≠ 0 ∧ ∀ x y : L, ⁅⁅x, y⁆, m⁆ = 0 := by
  have := isNilpotent_derivedSeries_of_isSolvable (K := K) (L := L) M
  have := nontrivial_max_triv_of_isNilpotent K (derivedSeries K L 1) M
  obtain ⟨⟨m, hm⟩, hm0⟩ := exists_ne (0 : maxTrivSubmodule K (derivedSeries K L 1) M)
  exact ⟨m, fun h ↦ hm0 (Subtype.ext h), fun x y ↦ (mem_maxTrivSubmodule _ _ _ _).mp hm
    ⟨⁅x, y⁆, LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)⟩⟩

/-- The derived algebra of a finite-dimensional solvable Lie algebra in characteristic zero
is contained in its nilradical. -/
theorem derivedSeries_le_nilradical_of_isSolvable [IsSolvable L] [FiniteDimensional K L] :
    derivedSeries K L 1 ≤ LieAlgebra.nilradical K L := by
  have := isNilpotent_derivedSeries_of_isSolvable (K := K) (L := L) L
  exact LieIdeal.le_nilradical K L _
    ((LieIdeal.isNilpotent_iff_isNilpotent_ambient _).mpr this)

section Triangularizable

variable {U V : Type*} [LieRing U] [LieAlgebra K U] [IsSolvable U] [AddCommGroup V] [Module K V]
  [LieRingModule U V] [LieModule K U V] [IsTriangularizable K U V] [LieRingModule L V]
  [LieModule K L V] [FiniteDimensional K V]

/-- Let `U` be a solvable Lie algebra acting triangularizably on `V`, and let `L` stabilize every
`U`-submodule of `V`. Above every proper `U`-submodule `W` there is a larger one which the derived
algebra of `L` maps into `W`. -/
private theorem exists_gt_forall_lie_mem_of_ne_top
    (h : ∀ W : LieSubmodule K U V, ∀ x : L, ∀ w ∈ W, ⁅x, w⁆ ∈ W) {W : LieSubmodule K U V}
    (hW : W ≠ ⊤) : ∃ W' > W, ∀ x ∈ derivedSeries K L 1, ∀ w ∈ W', ⁅x, w⁆ ∈ W := by
  -- By Lie's theorem `V ⧸ W` contains an eigenvector of `U`. Let `v` be a representative.
  have : Nontrivial (V ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr (by simpa using hW)
  have hsurj := LieSubmodule.Quotient.surjective_mk' W
  have := (LieSubmodule.Quotient.mk' W).isTriangularizable_of_surjective hsurj
  obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable K U (V ⧸ W)
  obtain ⟨⟨v', hv⟩, hv0⟩ := exists_ne (0 : weightSpace (V ⧸ W) χ)
  obtain ⟨v, rfl⟩ := hsurj v'
  have hv (u : U) : ⁅u, LieSubmodule.Quotient.mk' W v⁆ = χ u • LieSubmodule.Quotient.mk' W v :=
    (mem_weightSpace _ _).mp hv u
  let P : LieSubmodule K U (V ⧸ W) :=
    { K ∙ LieSubmodule.Quotient.mk' W v with
      lie_mem := fun {u w} hw ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [lie_smul, hv]
        exact Submodule.smul_mem _ _ <| Submodule.smul_mem _ _ <|
          Submodule.mem_span_singleton_self _ }
  let W' := P.comap (LieSubmodule.Quotient.mk' W)
  have hmem {w : V} : w ∈ W' ↔ ∃ a : K, w - a • v ∈ W := by
    rw [LieSubmodule.mem_comap]
    refine Submodule.mem_span_singleton.trans (exists_congr fun a ↦ ?_)
    rw [← LieSubmodule.Quotient.mk_eq_zero, map_sub, map_smul, sub_eq_zero, eq_comm]
  have hvW' : v ∈ W' := hmem.mpr ⟨1, by simp⟩
  refine ⟨W', lt_of_le_of_ne (fun w hw ↦ hmem.mpr ⟨0, by simpa using hw⟩) fun hWW' ↦
    hv0 (Subtype.ext ((LieSubmodule.Quotient.mk_eq_zero W).mpr (hWW' ▸ hvW'))), ?_⟩
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ]
  refine LieIdeal.lie_mem_of_mem_lie (W := W'.toSubmodule) (W' := W.toSubmodule)
    fun x _ y _ w hw ↦ ?_
  -- The elements `x` and `y` of `L` map `v` to multiples of `v` modulo `W`.
  obtain ⟨c, hw⟩ := hmem.mp hw
  obtain ⟨a, hx⟩ := hmem.mp (h W' x v hvW')
  obtain ⟨b, hy⟩ := hmem.mp (h W' y v hvW')
  have heq : ⁅⁅x, y⁆, w⁆ = ⁅⁅x, y⁆, w - c • v⁆ + c • ((⁅x, ⁅y, v⁆ - b • v⁆ + b • (⁅x, v⁆ - a • v)) -
      (⁅y, ⁅x, v⁆ - a • v⁆ + a • (⁅y, v⁆ - b • v))) := by
    simp only [lie_sub, lie_smul, smul_sub, smul_comm a b v, lie_lie, smul_add]
    abel
  rw [heq]
  exact add_mem (h W _ _ hw) (Submodule.smul_mem _ _ (sub_mem
    (add_mem (h W _ _ hy) (Submodule.smul_mem _ _ hx))
    (add_mem (h W _ _ hx) (Submodule.smul_mem _ _ hy))))

/-- Let `U` be a solvable Lie algebra over a field of characteristic zero which acts
triangularizably on a finite-dimensional space `V`. If a Lie algebra `L` acting on `V` stabilizes
every `U`-submodule of `V`, then the derived algebra of `L` acts nilpotently on `V`. -/
theorem isNilpotent_derivedSeries_of_forall_lie_mem
    (h : ∀ W : LieSubmodule K U V, ∀ x : L, ∀ w ∈ W, ⁅x, w⁆ ∈ W) :
    LieModule.IsNilpotent (derivedSeries K L 1) V := by
  let D := derivedSeries K L 1
  -- A maximal `U`-submodule contained in the upper central series of `V` for `D` is all of `V`.
  obtain ⟨W, -, hW⟩ := exists_maximal_ge_of_wellFoundedGT (α := LieSubmodule K U V)
    (fun W ↦ ∃ i, ∀ w ∈ W, w ∈ (⊥ : LieSubmodule K D V).ucs i) ⊥ ⟨0, by simp⟩
  obtain ⟨i, hi⟩ := hW.prop
  refine (isNilpotent_iff_exists_ucs_eq_top K).mpr ⟨i, eq_top_iff.mpr fun v _ ↦ hi v ?_⟩
  by_contra hv
  obtain ⟨W', hWW', hW'⟩ := exists_gt_forall_lie_mem_of_ne_top h (W := W) fun hW ↦
    hv (hW ▸ LieSubmodule.mem_top v)
  refine hWW'.not_ge (hW.le_of_ge ⟨i + 1, fun w hw ↦ ?_⟩ hWW'.le)
  rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer]
  intro x
  rw [LieIdeal.coe_bracket_of_module]
  exact hi _ (hW' x x.property w hw)

/-- Let `U` be a solvable Lie algebra over a field of characteristic zero which acts
triangularizably on a finite-dimensional space `V`. A Lie algebra which acts faithfully on `V` and
stabilizes every `U`-submodule of `V` is solvable. -/
theorem isSolvable_of_forall_lie_mem [IsFaithful K L V]
    (h : ∀ W : LieSubmodule K U V, ∀ x : L, ∀ w ∈ W, ⁅x, w⁆ ∈ W) : IsSolvable L := by
  have := isNilpotent_derivedSeries_of_forall_lie_mem h
  have : IsFaithful K (derivedSeries K L 1) V := (isFaithful_iff' ..).mpr fun x hx ↦
    Subtype.ext <| (isFaithful_iff' ..).mp ‹IsFaithful K L V› x fun v ↦ by
      rw [← LieIdeal.coe_bracket_of_module, hx]
  have := LieModule.lieRing_isNilpotent_of_isFaithful K (derivedSeries K L 1) V
  obtain ⟨k, hk⟩ := IsSolvable.solvable K (derivedSeries K L 1)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  exact IsSolvable.mk (R := K) (k := k + 1) (by rwa [derivedSeries_def, derivedSeriesOfIdeal_add])

end Triangularizable

/-- **A nilpotently acting element of a solvable Lie algebra is orthogonal to the whole algebra**
for the trace form of a representation in characteristic zero. On an infinite-dimensional
representation all traces are zero by convention. -/
theorem _root_.IsNilpotent.traceForm_eq_zero_of_isSolvable [IsSolvable L] {M : Type*}
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] {x : L}
    (hx : IsNilpotent (toEnd K L M x)) (y : L) :
    traceForm K L M x y = 0 := by
  by_cases hM : Module.Finite K M; swap
  · rw [traceForm_apply_apply, LinearMap.trace_eq_zero_of_not_finite hM, LinearMap.zero_apply]
  -- The element spans together with the derived algebra `D` an ideal `I` acting nilpotently.
  let D : LieIdeal K L := ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆
  let I : LieIdeal K L :=
    { (K ∙ x) ⊔ D.toSubmodule with
      lie_mem := fun {z m} _ ↦ Submodule.mem_sup_right
        (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top z) (LieSubmodule.mem_top m)) }
  have : IsSolvable (⊤ : LieIdeal K L) := inferInstance
  refine traceForm_eq_zero_of_forall_isNilpotent_of_mem_lieIdeal (I := I) (fun z hz ↦ ?_)
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)) y
  exact D.isNilpotent_toEnd_of_mem_span_singleton_sup
    (fun z hz ↦ LieIdeal.isNilpotent_toEnd_of_mem_lie_solvable _ M hz) hx hz

end TauCeti
