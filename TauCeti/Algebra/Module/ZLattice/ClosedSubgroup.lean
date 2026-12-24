/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Topology.Algebra.Module.CoordAddSubgroup
import TauCeti.Algebra.Module.ZLattice.Cylinder
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.SumExtend
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Module.DiscreteSubgroup

/-!
# Closed subgroups of a finite-dimensional real space

A closed additive subgroup `H` of a finite-dimensional Hausdorff real topological vector space `E`
is, in the coordinates of a suitable basis, the set of vectors with arbitrary coordinates on a set
`s` of indices, integer coordinates on a disjoint set `t`, and zero coordinates elsewhere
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

## References

* N. Bourbaki, *General Topology*, Chapter VII, § 1, no. 2, Theorem 2 (closed subgroups of `ℝⁿ`),
  and no. 5 (quotient groups of `ℝⁿ`).
* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis I*, § 9.
-/

public section

open Module Submodule

namespace AddSubgroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- A discrete additive subgroup of a finite-dimensional Hausdorff real topological vector space is
the `ℤ`-span of a finite family which is linearly independent over `ℝ`. -/
private theorem exists_linearIndependent_span_int_eq (L : AddSubgroup E) [DiscreteTopology L] :
    ∃ (r : ℕ) (w : Fin r → E),
      LinearIndependent ℝ w ∧ (span ℤ (Set.range w)).toAddSubgroup = L := by
  -- Pass to `ℝⁿ`, which has a norm, and take a `ℤ`-basis there.
  let φ := (Module.finBasis ℝ E).equivFunL
  let f := φ.symm.toLinearEquiv.toLinearMap
  have hf : Function.Surjective f.toAddMonoidHom := φ.symm.surjective
  let L' := L.comap f.toAddMonoidHom
  have : DiscreteTopology L' :=
    DiscreteTopology.preimage_of_continuous_injective (L : Set E) φ.symm.continuous φ.symm.injective
  obtain ⟨B, hB⟩ := L'.exists_basis_span_range_comp_inl_eq
  refine ⟨_, f ∘ B ∘ Sum.inl,
    (B.linearIndependent.comp _ Sum.inl_injective).map' f φ.symm.toLinearEquiv.ker, ?_⟩
  rw [Set.range_comp, ← LinearMap.coe_restrictScalars ℤ f, Submodule.span_image,
    Submodule.map_toAddSubgroup, hB]
  exact AddSubgroup.map_comap_eq_self_of_surjective hf L

/-- **Closed subgroups of a finite-dimensional real space.** A closed additive subgroup `H` of a
finite-dimensional Hausdorff real topological vector space `E` is, in the coordinates of a suitable
basis, the set of vectors with arbitrary coordinates on a set `s` of indices, integer coordinates on
a disjoint set `t`, and zero coordinates elsewhere. -/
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
  obtain ⟨r, w, hw, hwL⟩ := exists_linearIndependent_span_int_eq L
  have hH' : H = (H.lineal ℝ).toAddSubgroup ⊔ L := by
    rw [show L = W.toAddSubgroup ⊓ H from inf_comm _ _, ← sup_inf_assoc_of_le _ (lineal_le ℝ H),
      ← Submodule.sup_toAddSubgroup, hVW.sup_eq_top, Submodule.top_toAddSubgroup, top_inf_eq]
  -- A basis of the subspace and the `ℤ`-basis of the trace are jointly independent over `ℝ`.
  let u := Module.finBasis ℝ (H.lineal ℝ)
  have hwW : span ℝ (Set.range w) ≤ W := span_le.2 <| by
    rintro _ ⟨i, rfl⟩
    exact (hwL.le (subset_span (Set.mem_range_self i) : w i ∈ span ℤ (Set.range w))).2
  have hli : LinearIndependent ℝ (Sum.elim (fun i ↦ (u i : E)) w) :=
    u.linearIndependent_coe_basis.sum_type hw
      (by rw [u.span_range_coe]; exact hVW.disjoint.mono_right hwW)
  obtain ⟨b, hb, -⟩ := hli.exists_basis_sum_fin_of_span_union_eq_top (S := Set.univ) (by simp)
  let e : _ ≃ Fin (finrank ℝ E) := Finite.equivFinOfCardEq (finrank_eq_nat_card_basis b).symm
  have hs : b.reindex e ∘ e ∘ Sum.inl ∘ Sum.inl = fun i ↦ (u i : E) := by
    ext i
    simp [hb]
  have ht : b.reindex e ∘ e ∘ Sum.inl ∘ Sum.inr = w := by
    ext i
    simp [hb]
  have hst : Disjoint (Set.range (e ∘ Sum.inl ∘ Sum.inl)) (Set.range (e ∘ Sum.inl ∘ Sum.inr)) :=
    Set.disjoint_range_iff.2 fun i j h ↦ by simpa using e.injective h
  refine ⟨b.reindex e, _, _, hst, ?_⟩
  rw [Basis.coordAddSubgroup_eq_sup _ hst, ← Set.range_comp, ← Set.range_comp, hs, ht,
    u.span_range_coe, hwL]
  exact hH'

/-- **Closed subgroups of `ℝⁿ` and their quotients.** For a closed additive subgroup `H` of a
finite-dimensional Hausdorff real topological vector space `E`, there are `a`, `b`, `c` with
`a + b + c = dim E` such that `H` is isomorphic to `ℝᵃ × ℤᵇ` and `E ⧸ H` to `ℝᶜ × (ℝ/ℤ)ᵇ`. Here
`a` is the dimension of the largest linear subspace contained in `H`, and `a + b` is the dimension
of the span of `H`. -/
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

end AddSubgroup
