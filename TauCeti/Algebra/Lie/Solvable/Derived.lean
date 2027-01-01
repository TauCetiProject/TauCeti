/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Lie.Engel
public import Mathlib.Algebra.Lie.TraceForm
public import TauCeti.Algebra.Lie.Nilradical
import TauCeti.Algebra.Lie.NilpotentExtension
import TauCeti.Algebra.Lie.Solvable.NilpotentAction
import TauCeti.Algebra.Lie.TraceForm
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# The derived algebra of a solvable Lie algebra

In characteristic zero, the derived algebra of a solvable Lie algebra acts nilpotently on
any finite-dimensional module. In particular the derived algebra of a finite-dimensional
solvable Lie algebra is nilpotent and lies in its nilradical. This is the structural input
for controlling images of derivations by adjoining a derivation as a new Lie algebra element.

By Engel's theorem, every nonzero finite-dimensional module therefore has a nonzero vector that the
derived algebra kills. This is the part of Lie's theorem that holds over a field that is not
algebraically closed.

In the other direction, over any base ring, a Lie algebra acting faithfully on `V` which stabilizes
every submodule stable under some nilpotently acting Lie algebra is solvable.

Let `x` be an element of a solvable Lie algebra over a field of characteristic zero which acts
nilpotently on a finite-dimensional representation. Together with the derived algebra it spans an
ideal acting nilpotently. Hence `x` is orthogonal to the whole Lie algebra for the trace form. On an
infinite-dimensional representation the trace form vanishes, because traces are zero by convention.

The first statement is the case of the top ideal in
`LieIdeal.isNilpotent_toEnd_of_mem_lie_solvable`.

## Main results

* `TauCeti.isNilpotent_derivedSeries_of_isSolvable`: the derived algebra of a solvable Lie algebra
  acts nilpotently.
* `TauCeti.exists_ne_zero_forall_lie_lie_eq_zero`: a nonzero finite-dimensional module has a nonzero
  vector that all brackets kill.
* `TauCeti.derivedSeries_le_nilradical_of_isSolvable`: the derived algebra of a finite-dimensional
  solvable Lie algebra is contained in the nilradical.
* `TauCeti.isSolvable_of_forall_lie_mem_of_isNilpotent`: a Lie algebra acting faithfully and
  stabilizing every submodule stable under a nilpotently acting subalgebra is solvable.
* `IsNilpotent.traceForm_eq_zero_of_isSolvable`: in characteristic zero, an element acting
  nilpotently is orthogonal to a solvable Lie algebra for the trace form.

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

/-- A derived algebra is spanned by brackets, so it maps `W` into `W'` if these brackets do. -/
private theorem lie_mem_of_mem_derivedSeries_succ {R M V : Type*} [CommRing R] [LieRing M]
    [LieAlgebra R M] [AddCommGroup V] [Module R V] [LieRingModule M V] [LieModule R M V] {j : ℕ}
    {W W' : Submodule R V} (h : ∀ a ∈ derivedSeries R M j, ∀ b ∈ derivedSeries R M j,
      ∀ w ∈ W, ⁅⁅a, b⁆, w⁆ ∈ W') : ∀ x ∈ derivedSeries R M (j + 1), ∀ w ∈ W, ⁅x, w⁆ ∈ W' := by
  intro x hx w hw
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a, ha, b, hb, rfl⟩ := hx; exact h a ha b hb w hw
  | zero => simp
  | add x y _ _ hx hy => rw [add_lie]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_lie]; exact Submodule.smul_mem _ r hx

/-- Let `L` act faithfully on `V`, let `U` be a Lie subalgebra of `L` such that `V` is a nilpotent
`U`-module, and let `M` be a Lie subalgebra which stabilizes every submodule of `V` that `U`
stabilizes. Then `M` is solvable. -/
theorem isSolvable_of_forall_lie_mem_of_isNilpotent {R L V : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
    [IsFaithful R L V] {U M : LieSubalgebra R L} [LieModule.IsNilpotent U V]
    (h : ∀ W : Submodule R V, (∀ u ∈ U, ∀ w ∈ W, ⁅u, w⁆ ∈ W) → ∀ m ∈ M, ∀ w ∈ W, ⁅m, w⁆ ∈ W) :
    IsSolvable M := by
  -- Let `W i` be the lower central series of `V` as a `U`-module. Modulo `W (i + 1)`, every vector
  -- of `W i` is an eigenvector of `M`. So the derived algebra of `M` maps `W i` into `W (i + 1)`,
  -- and by induction the `(j + 1)`-st derived algebra maps `W i` into `W (i + j + 1)`.
  let W (i : ℕ) : Submodule R V := (lowerCentralSeries R U V i).toSubmodule
  have hW : Antitone W := fun _ _ hij ↦ antitone_lowerCentralSeries R U V hij
  have hU (i : ℕ) {u : L} (hu : u ∈ U) {w : V} (hw : w ∈ W i) : ⁅u, w⁆ ∈ W (i + 1) := by
    have := LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (R := R) (L := U) (⟨u, hu⟩ : U)) hw
    rwa [← lowerCentralSeries_succ] at this
  have hWM (i : ℕ) (m : M) {w : V} (hw : w ∈ W i) : ⁅m, w⁆ ∈ W i :=
    h (W i) (fun u hu w hw ↦ hW i.le_succ (hU i hu hw)) m m.property w hw
  have hsc (i : ℕ) (m : M) {w : V} (hw : w ∈ W i) :
      ∃ a : R, ∃ w' ∈ W (i + 1), ⁅m, w⁆ = a • w + w' := by
    obtain ⟨_, ha, w', hw', heq⟩ := Submodule.mem_sup.mp <|
      h ((R ∙ w) ⊔ W (i + 1)) (fun u hu z hz ↦ Submodule.mem_sup_right <| hU i hu <|
        (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hw) (hW i.le_succ) : _ ≤ W i) hz)
        m m.property w (Submodule.mem_sup_left (Submodule.mem_span_singleton_self w))
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ha
    exact ⟨a, w', hw', heq.symm⟩
  have key (j : ℕ) : ∀ i, ∀ x ∈ derivedSeries R M (j + 1), ∀ w ∈ W i, ⁅x, w⁆ ∈ W (i + j + 1) := by
    induction j with
    | zero =>
      refine fun i ↦ lie_mem_of_mem_derivedSeries_succ fun a _ b _ w hw ↦ ?_
      obtain ⟨α, w₁, hw₁, ha⟩ := hsc i a hw
      obtain ⟨β, w₂, hw₂, hb⟩ := hsc i b hw
      have : ⁅⁅a, b⁆, w⁆ = (β • w₁ + ⁅a, w₂⁆) - (α • w₂ + ⁅b, w₁⁆) := by
        simp only [lie_lie, ha, hb, lie_add, lie_smul, smul_add, smul_comm α β w]
        abel
      rw [this]
      exact sub_mem (add_mem (Submodule.smul_mem _ _ hw₁) (hWM _ a hw₂))
        (add_mem (Submodule.smul_mem _ _ hw₂) (hWM _ b hw₁))
    | succ j ih =>
      refine fun i ↦ lie_mem_of_mem_derivedSeries_succ fun a ha b hb w hw ↦ ?_
      rw [lie_lie]
      exact hW (by omega : i + (j + 1) + 1 ≤ i + j + 1 + j + 1)
        (sub_mem (ih _ a ha _ (ih i b hb w hw)) (ih _ b hb _ (ih i a ha w hw)))
  obtain ⟨n, hn⟩ := LieModule.IsNilpotent.nilpotent R U V
  refine IsSolvable.mk (R := R) (k := n + 1) ((LieSubmodule.eq_bot_iff _).mpr fun x hx ↦ ?_)
  refine IsFaithful.injective_toEnd (R := R) (M := V) (LinearMap.ext fun v ↦ ?_)
  have := hW (show n ≤ 0 + n + 1 by omega) (key n 0 x hx v (by simp [W]))
  simpa [W, hn] using this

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
