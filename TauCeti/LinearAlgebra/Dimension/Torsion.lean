/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Module.Torsion.Domain

/-!
# The rank of a direct sum of cyclic submodules

Let `R` be a commutative domain and `M` an `R`-module that is the internal direct sum of cyclic
submodules `R ∙ t a`. Each summand is either free of rank one, when the annihilator
`Ideal.torsionOf R M (t a)` of its generator vanishes, or torsion, when it does not. So the rank of
`M` counts the free summands
(`TauCeti.lift_rank_eq_lift_mk_of_isInternal_span_singleton`,
`TauCeti.finrank_eq_natCard_of_isInternal_span_singleton`).

The structure theorem for finitely generated graded modules over a polynomial ring
(`TauCeti.InternalGrading.exists_isInternal_span_singleton`) produces such decompositions, with
free summands the towers. So the number of towers in any of them is the rank of the module.

The generators with zero annihilator are linearly independent
(`Ideal.iSupIndep.linearIndependent'`), the sum of the other summands is torsion and has rank
zero, and the count follows from rank-nullity over a domain
(`rank_quotient_add_rank_of_isDomain`).
-/

public section

open Cardinal

namespace TauCeti

universe u v

variable {R : Type*} {M : Type u} {α : Type v} [CommRing R] [IsDomain R] [AddCommGroup M]
  [Module R M] [DecidableEq α] {t : α → M}

/-- **The rank of a direct sum of cyclic submodules.** Over a domain, if `M` is the internal direct
sum of cyclic submodules `R ∙ t a`, the rank of `M` is the number of generators `t a` with zero
annihilator. -/
theorem lift_rank_eq_lift_mk_of_isInternal_span_singleton
    (h : DirectSum.IsInternal fun a ↦ R ∙ t a) :
    lift.{v} (Module.rank R M) = lift.{u} #{a // Ideal.torsionOf R M (t a) = ⊥} := by
  set T : Set α := {a | Ideal.torsionOf R M (t a) = ⊥}
  let P : Submodule R M := ⨆ a ∈ T, R ∙ t a
  let Q : Submodule R M := ⨆ a ∈ Tᶜ, R ∙ t a
  have hind := h.submodule_iSupIndep
  have hPQ : IsCompl P Q := by
    refine ⟨hind.disjoint_biSup_biSup disjoint_compl_right, codisjoint_iff.2 ?_⟩
    rw [← h.submodule_iSup_eq_top, iSup_split _ (· ∈ T)]
    simp only [P, Q, Set.mem_compl_iff]
  -- The summands with nonzero annihilator are torsion, so `Q` has rank zero.
  have hQ : Module.rank R Q = 0 := by
    refine rank_eq_zero_iff.2 fun x ↦ ?_
    have hQT : Q ≤ Submodule.torsion R M := iSup₂_le fun a ha ↦
      (Submodule.span_singleton_le_iff_mem _ _).2 (Ideal.torsionOf_ne_bot_iff_mem_torsion.1 ha)
    obtain ⟨⟨r, hr⟩, hrx⟩ := (Submodule.mem_torsion_iff _).1 (hQT x.property)
    exact ⟨r, nonZeroDivisors.ne_zero hr, Subtype.ext hrx⟩
  -- The generators with zero annihilator are linearly independent and span `P`.
  have hli : LinearIndependent R fun a : T ↦ t a :=
    Ideal.iSupIndep.linearIndependent' (hind.comp Subtype.val_injective) fun a ↦ a.property
  have hP : P = Submodule.span R (Set.range fun a : T ↦ t a) := by
    rw [Submodule.span_range_eq_iSup]
    exact iSup_subtype'
  have hrank := rank_quotient_add_rank_of_isDomain Q
  rw [hQ, add_zero, (Q.quotientEquivOfIsCompl P hPQ.symm).rank_eq, hP] at hrank
  rw [← hrank]
  exact (Module.Basis.span hli).mk_eq_rank.symm

/-- **The rank of a direct sum of cyclic submodules**, as a natural number. Over a domain, if `M`
is the internal direct sum of cyclic submodules `R ∙ t a`, its `finrank` is the number of
generators `t a` with zero annihilator. Both sides are `0` when there are infinitely many such
generators. -/
theorem finrank_eq_natCard_of_isInternal_span_singleton
    (h : DirectSum.IsInternal fun a ↦ R ∙ t a) :
    Module.finrank R M = Nat.card {a // Ideal.torsionOf R M (t a) = ⊥} := by
  have := congrArg toNat (lift_rank_eq_lift_mk_of_isInternal_span_singleton h)
  rwa [toNat_lift, toNat_lift, toNat_mk] at this

end TauCeti
