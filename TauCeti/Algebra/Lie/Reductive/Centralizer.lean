/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.TraceForm
import TauCeti.LinearAlgebra.Semisimple

/-!
# Centralizers of semisimple elements in reductive Lie algebras

Let `L` be a finite-dimensional reductive Lie algebra over a field of characteristic zero and
`h ∈ L` an element with `ad h` semisimple. The centralizer of `h` is again reductive. For example,
the Levi subalgebras of a parabolic subalgebra of `L` are such centralizers.

Reductivity is detected by a trace form. Let `V` be a finite-dimensional representation of a Lie
algebra `L` such that no nonzero element of `[L, L]` is orthogonal to `L` for the trace form of `V`.
Then `L` is reductive. For the centralizer of `h` the representation is `L` itself: since `ad h` is
semisimple, `L` is the sum of the centralizer and of the image of `ad h`, which are orthogonal for
the Killing form.

## Main results

* `TauCeti.isNilpotent_toEnd_of_mem_center_of_mem_derivedSeries`: a central element of `[L, L]` acts
  nilpotently on every finite-dimensional representation.
* `TauCeti.hasCentralRadical_of_eq_zero_of_forall_traceForm_eq_zero`: the trace form criterion.
* `TauCeti.hasCentralRadical_of_forall_mem_iff_lie_eq_zero`: the centralizer of a semisimple element
  is reductive.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter I, §6.4, for the trace form criterion.
* J. Dixmier, *Enveloping Algebras*, AMS GSM 11 (1996), §1.7, for centralizers.
-/

public section

open LieAlgebra LieModule

namespace TauCeti

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

section TraceForm

variable (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
  [FiniteDimensional K V]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A central element of the derived ideal acts nilpotently in every finite-dimensional
representation: the traces of its powers vanish. -/
theorem isNilpotent_toEnd_of_mem_center_of_mem_derivedSeries {z : L} (hz : z ∈ center K L)
    (hzD : z ∈ derivedSeries K L 1) : IsNilpotent (toEnd K L V z) := by
  refine LinearMap.isNilpotent_iff_forall_trace_pow_eq_zero.2 fun k hk ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  have hc (a : L) : Commute (toEnd K L V z ^ k) (toEnd K L V a) := by
    refine Commute.pow_left (commute_toEnd_of_lie_eq_zero V ?_) k
    rw [← lie_skew, (mem_maxTrivSubmodule K L L z).1 hz a, neg_zero]
  -- `w ↦ tr(z ^ k w)` is a linear form which vanishes on brackets
  let f : L →ₗ[K] K := LinearMap.trace K V ∘ₗ LinearMap.mulLeft K (toEnd K L V z ^ k) ∘ₗ
    (toEnd K L V : L →ₗ[K] Module.End K V)
  have hf : (derivedSeries K L 1).toSubmodule ≤ LinearMap.ker f := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro _ ⟨a, -, b, -, rfl⟩
    have h := LinearMap.trace_mul_comm K (toEnd K L V a) (toEnd K L V z ^ k * toEnd K L V b)
    simp only [f, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LieHom.coe_toLinearMap,
      LinearMap.mulLeft_apply, LieHom.map_lie, Ring.lie_def, map_sub]
    rw [← mul_assoc, (hc a).eq, mul_assoc, h, mul_assoc, sub_self]
  simpa [f, pow_succ] using hf hzD

/-- Under the hypothesis of the trace form criterion, an abelian ideal contained in the derived
ideal is zero. -/
private theorem eq_bot_of_isLieAbelian_of_le_derivedSeries
    (hV : ∀ x ∈ derivedSeries K L 1, (∀ y, traceForm K L V x y = 0) → x = 0)
    (A : LieIdeal K L) [IsLieAbelian A] (hA : A ≤ derivedSeries K L 1) : A = ⊥ := by
  have hAA {x y : L} (hx : x ∈ A) (hy : y ∈ A) : ⁅x, y⁆ = 0 := LieIdeal.lie_eq_zero_of_mem hx hy
  -- a bracket of `A` with `L` acts nilpotently on `V`, hence vanishes
  have hcenter : A ≤ center K L := fun a ha ↦ (mem_maxTrivSubmodule K L L a).2 fun m ↦ by
    have hma : ⁅a, m⁆ ∈ A := lie_mem_left K L A a m ha
    have hnil : IsNilpotent (toEnd K L V ⁅a, m⁆) := by
      rw [LieHom.map_lie]
      refine LinearMap.isNilpotent_lie_of_lie_lie_eq_zero ?_
      rw [← LieHom.map_lie, ← LieHom.map_lie, hAA ha hma, map_zero]
    rw [← lie_skew, hV _ (lie_mem_derivedSeries_one a m) fun y ↦
      traceForm_eq_zero_of_isNilpotent_of_lie_lie_eq_zero hnil
        (hAA hma (lie_mem_left K L A _ y hma)), neg_zero]
  refine (LieSubmodule.eq_bot_iff _).2 fun a ha ↦ hV a (hA ha) fun y ↦ ?_
  refine traceForm_eq_zero_of_isNilpotent_of_lie_eq_zero
    (isNilpotent_toEnd_of_mem_center_of_mem_derivedSeries V (hcenter ha) (hA ha)) ?_
  rw [← lie_skew, (mem_maxTrivSubmodule K L L a).1 (hcenter ha) y, neg_zero]

/-- **A trace form criterion for reductivity.** A Lie algebra is reductive if it has a
finite-dimensional representation `V` such that the only element of the derived ideal orthogonal to
the whole algebra for the trace form of `V` is zero. -/
theorem hasCentralRadical_of_eq_zero_of_forall_traceForm_eq_zero
    (hV : ∀ x ∈ derivedSeries K L 1, (∀ y, traceForm K L V x y = 0) → x = 0)
    [IsNoetherian K L] : HasCentralRadical K L := by
  refine hasCentralRadical_of_radical_le K L fun x hx ↦ ?_
  let J := radical K L ⊓ derivedSeries K L 1
  have : IsSolvable J := le_solvable_ideal_solvable (inf_le_left (b := derivedSeries K L 1))
    inferInstance
  have hJ : J = ⊥ := by
    rw [← abelian_of_solvable_ideal_eq_bot_iff]
    have := abelian_derivedAbelianOfIdeal J
    exact eq_bot_of_isLieAbelian_of_le_derivedSeries V hV _
      ((derivedAbelianOfIdeal_le J).trans inf_le_right)
  refine (mem_maxTrivSubmodule K L L x).2 fun y ↦ ?_
  have : ⁅y, x⁆ ∈ J := ⟨lie_mem_right K L _ y x hx, lie_mem_derivedSeries_one y x⟩
  rwa [hJ, LieSubmodule.mem_bot] at this

end TraceForm

/-- **The centralizer of a semisimple element of a reductive Lie algebra is reductive.** The
centralizer of `h` is given as a subalgebra `S` with this membership condition. -/
theorem hasCentralRadical_of_forall_mem_iff_lie_eq_zero [FiniteDimensional K L]
    [HasCentralRadical K L] {h : L} (hh : (ad K L h).IsSemisimple) (S : LieSubalgebra K L)
    (hS : ∀ x, x ∈ S ↔ ⁅h, x⁆ = 0) : HasCentralRadical K S := by
  refine hasCentralRadical_of_eq_zero_of_forall_traceForm_eq_zero L fun x hx hxS ↦ Subtype.ext ?_
  have hxD : (x : L) ∈ derivedSeries K L 1 := S.incl.map_mem_derivedSeries 1 hx
  have hxZ : (x : L) ∈ center K L := by
    rw [← killingCompl_top_eq_center, LieIdeal.mem_killingCompl]
    intro y _
    obtain ⟨u, v, hu, ⟨w, rfl⟩, rfl⟩ :=
      Submodule.codisjoint_iff_exists_add_eq.mp hh.isCompl_ker_range.codisjoint y
    have hu' : killingForm K L x u = 0 := hxS ⟨u, (hS u).2 hu⟩
    have hw : killingForm K L x ⁅h, w⁆ = 0 := by
      rw [← traceForm_apply_lie_apply, ← lie_skew, (hS x).1 x.property]
      simp
    rw [traceForm_comm, map_add, hu', ad_apply, hw, add_zero]
  have := center_inf_derivedSeries_eq_bot K L
  exact (LieSubmodule.mem_bot (R := K) (L := L) _).1 (this ▸ ⟨hxZ, hxD⟩)

end TauCeti
