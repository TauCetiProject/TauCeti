/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Topology.Algebra.Module.CoordAddSubgroup
import TauCeti.Algebra.Module.ZLattice.Cylinder
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.SumExtend
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Module.CompactQuotient
import TauCeti.Topology.Algebra.Module.DiscreteSubgroup

/-!
# Closed subgroups of a finite-dimensional real space

A closed additive subgroup `H` of a finite-dimensional real normed space `E` is, in the coordinates
of a suitable basis, the set of vectors with arbitrary coordinates on a set `s` of indices, integer
coordinates on a disjoint set `t`, and zero coordinates elsewhere
(`AddSubgroup.exists_basis_of_isClosed`). Hence `H` is isomorphic to `ℝᵃ × ℤᵇ` and `E ⧸ H` to
`ℝᶜ × (ℝ/ℤ)ᵇ`, with `a + b + c = dim E`. The numbers are determined by `H`: `a` is the dimension of
the largest linear subspace `H.lineal ℝ` contained in `H`, and `a + b` is the dimension of the
span of `H`.

The basis is obtained by splitting off the subspace `V = H.lineal ℝ`. The trace of `H` on a
complement of `V` is closed and contains no line, so it is discrete, and a `ℤ`-basis of it is
linearly independent over `ℝ`.

## Main results

* `AddSubgroup.exists_basis_of_isClosed`: the normal form of a closed subgroup.
* `AddSubgroup.exists_continuousAddEquiv_quotient_of_isClosed`: the isomorphism types of a closed
  subgroup and of the quotient by it.
* `AddSubgroup.compactSpace_quotient_iff_span_eq_top`: the quotient by an additive subgroup is
  compact if and only if the subgroup spans the space.

## References

* N. Bourbaki, *General Topology*, Chapter VII, § 1, no. 2, Theorem 2 (closed subgroups of `ℝⁿ`),
  and no. 5 (quotient groups of `ℝⁿ`).
* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis I*, § 9.
-/

public section

open Filter Topology Module Submodule

namespace AddSubgroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Closed subgroups of a finite-dimensional real space.** A closed additive subgroup `H` of a
finite-dimensional real normed space `E` is, in the coordinates of a suitable basis, the set of
vectors with arbitrary coordinates on a set `s` of indices, integer coordinates on a disjoint set
`t`, and zero coordinates elsewhere. -/
theorem exists_basis_of_isClosed (H : AddSubgroup E) (hH : IsClosed (H : Set E)) :
    ∃ (v : Basis (Fin (finrank ℝ E)) ℝ E) (s t : Set (Fin (finrank ℝ E))),
      Disjoint s t ∧ H = v.coordAddSubgroup s t := by
  obtain ⟨W, hVW⟩ := (H.lineal ℝ).exists_isCompl
  -- The trace of `H` on `W` is closed and contains no line, so it is discrete.
  let L : AddSubgroup E := H ⊓ W.toAddSubgroup
  have hLc : IsClosed (L : Set E) := hH.inter W.isClosed_of_finiteDimensional
  have : DiscreteTopology L :=
    (discreteTopology_iff_forall_smul_mem_imp_eq_zero hLc).2 fun x hx ↦
      Submodule.disjoint_def.1 hVW.disjoint x (mem_lineal.2 fun r ↦ (hx r).1)
        (by simpa using (hx 1).2)
  obtain ⟨B, hwL⟩ := L.exists_basis_span_range_comp_inl_eq
  let w := B ∘ Sum.inl
  have hw : LinearIndependent ℝ w := B.linearIndependent.comp _ Sum.inl_injective
  have hH' : H = (H.lineal ℝ).toAddSubgroup ⊔ L := by
    refine le_antisymm (fun x hx ↦ ?_) (sup_le (lineal_le ℝ H) inf_le_left)
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hVW.sup_eq_top ▸ Submodule.mem_top (x := x))
    exact add_mem (mem_sup_left hy)
      (mem_sup_right ⟨by simpa using H.sub_mem hx (lineal_le ℝ H hy), hz⟩)
  -- A basis of the subspace and the `ℤ`-basis of the trace are jointly independent over `ℝ`.
  let u := Module.finBasis ℝ (H.lineal ℝ)
  have hu : span ℝ (Set.range ((H.lineal ℝ).subtype ∘ u)) = H.lineal ℝ := by
    rw [Set.range_comp, Submodule.span_image, u.span_eq,
      Submodule.map_subtype_top]
  have hwW : span ℝ (Set.range w) ≤ W := span_le.2 <| by
    rintro _ ⟨i, rfl⟩
    have : w i ∈ (span ℤ (Set.range w)).toAddSubgroup := subset_span ⟨i, rfl⟩
    exact (hwL ▸ this : w i ∈ L).2
  have hli : LinearIndependent ℝ (Sum.elim ((H.lineal ℝ).subtype ∘ u) w) :=
    (u.linearIndependent.map' _ (Submodule.ker_subtype _)).sum_type hw
      (by rw [hu]; exact hVW.disjoint.mono_right hwW)
  obtain ⟨b, hb, -⟩ := hli.exists_basis_sum_fin_of_span_union_eq_top (S := Set.univ) (by simp)
  obtain ⟨e⟩ : Nonempty (_ ≃ Fin (finrank ℝ E)) :=
    ⟨Finite.equivFinOfCardEq (finrank_eq_nat_card_basis b).symm⟩
  have hs : b.reindex e ∘ e ∘ Sum.inl ∘ Sum.inl = (H.lineal ℝ).subtype ∘ u := by
    ext i
    simp [hb]
  have ht : b.reindex e ∘ e ∘ Sum.inl ∘ Sum.inr = w := by
    ext i
    simp [hb]
  have hst : Disjoint (Set.range (e ∘ Sum.inl ∘ Sum.inl)) (Set.range (e ∘ Sum.inl ∘ Sum.inr)) :=
    Set.disjoint_range_iff.2 fun i j h ↦ by simpa using e.injective h
  refine ⟨b.reindex e, _, _, hst, ?_⟩
  rw [Basis.coordAddSubgroup_eq_sup _ hst, ← Set.range_comp, ← Set.range_comp, hs, ht, hu, hwL]
  exact hH'

/-- **Closed subgroups of `ℝⁿ` and their quotients.** For a closed additive subgroup `H` of a
finite-dimensional real normed space `E`, there are `a`, `b`, `c` with `a + b + c = dim E` such that
`H` is isomorphic to `ℝᵃ × ℤᵇ` and `E ⧸ H` to `ℝᶜ × (ℝ/ℤ)ᵇ`. Here `a` is the dimension of the
largest linear subspace contained in `H`, and `a + b` is the dimension of the span of `H`. -/
theorem exists_continuousAddEquiv_quotient_of_isClosed (H : AddSubgroup E)
    (hH : IsClosed (H : Set E)) :
    ∃ a b c : ℕ, a + b + c = finrank ℝ E ∧ a = finrank ℝ (H.lineal ℝ) ∧
      a + b = finrank ℝ (span ℝ (H : Set E)) ∧
      Nonempty (H ≃ₜ+ (Fin a → ℝ) × (Fin b → ℤ)) ∧
      Nonempty (E ⧸ H ≃ₜ+ (Fin c → ℝ) × (Fin b → UnitAddCircle)) := by
  obtain ⟨v, s, t, hst, rfl⟩ := H.exists_basis_of_isClosed hH
  have hu : (s ∪ t).ncard = s.ncard + t.ncard := Set.ncard_union_eq hst
  let es : s ≃ Fin s.ncard := Finite.equivFinOfCardEq (Nat.card_coe_set_eq s)
  let et : t ≃ Fin t.ncard := Finite.equivFinOfCardEq (Nat.card_coe_set_eq t)
  let ec : ↥(s ∪ t)ᶜ ≃ Fin (s ∪ t)ᶜ.ncard := Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  refine ⟨s.ncard, t.ncard, (s ∪ t)ᶜ.ncard, ?_, (v.finrank_lineal_coordAddSubgroup hst).symm,
    ?_, ⟨?_⟩, ⟨?_⟩⟩
  · rw [← hu, Set.ncard_add_ncard_compl, Nat.card_fin]
  · rw [v.finrank_span_coordAddSubgroup, hu]
  · exact (v.coordAddSubgroupEquiv hst).trans <| .sumCongr
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) es).toContinuousAddEquiv
      (ContinuousLinearEquiv.piCongrLeft ℤ (fun _ ↦ ℤ) et).toContinuousAddEquiv
  · exact (v.quotientCoordAddSubgroupEquiv s t).trans <| .sumCongr
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) ec).toContinuousAddEquiv
      (ContinuousLinearEquiv.piCongrLeft ℤ (fun _ ↦ UnitAddCircle) et).toContinuousAddEquiv

/-- The quotient of a finite-dimensional real normed space by an additive subgroup is compact if
and only if the subgroup spans the space. -/
theorem compactSpace_quotient_iff_span_eq_top (H : AddSubgroup E) :
    CompactSpace (E ⧸ H) ↔ span ℝ (H : Set E) = ⊤ := by
  refine ⟨fun _ ↦ H.span_eq_top_of_compactSpace_quotient, fun h ↦ ?_⟩
  -- The quotient map is periodic under the lattice spanned by a basis of `E` taken inside `H`.
  let b := Basis.ofSpan h.ge
  have := Module.Finite.finite_basis b
  have hb : (span ℤ (Set.range b)).toAddSubgroup ≤ H :=
    (span_le (p := H.toIntSubmodule)).2 <|
      Set.range_subset_iff.2 fun i ↦ Basis.ofSpan_subset h.ge (Set.mem_range_self i)
  refine ⟨?_⟩
  rw [← (QuotientAddGroup.mk_surjective (s := H)).range_eq]
  exact IsZLattice.isCompact_range_of_periodic (span ℤ (Set.range b)) _ continuous_quotient_mk'
    fun z w hw ↦ QuotientAddGroup.mk_add_of_mem z (hb hw)

end AddSubgroup
