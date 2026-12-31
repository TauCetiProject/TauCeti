/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Ramsey.UniversalMinimalFlow
import Mathlib.Data.Rat.Denumerable
import TauCeti.ModelTheory.Fraisse.AutGroup
import TauCeti.ModelTheory.Ramsey.ExtremelyAmenable
import TauCeti.ModelTheory.Ramsey.LinearOrder

/-!
# The universal minimal flow of the infinite symmetric group

Let `M` be a countably infinite set with the discrete topology, so that `Equiv.Perm M` is the
infinite symmetric group `S∞` with the topology of pointwise convergence. Glasner and Weiss showed
that its universal minimal flow is the space `TauCeti.BinRel.linearOrders M` of linear orders of
`M`, on which permutations act by relabelling.

The proof is the Kechris–Pestov–Todorčević computation. Transport the order of `ℚ` to `M` along a
bijection. The resulting dense linear order is ultrahomogeneous and its automorphism group is
extremely amenable (Pestov's theorem), so its age has the embedding Ramsey property. Read as an
expansion of the pure set `M`, in the language `Language.empty.sum Language.order`, it satisfies
the hypotheses of `TauCeti.EmbeddingRamsey.isUniversalMinimalFlow_orbitClosure_iff`. The ordering
property holds because any two linear orders of a finite set differ by a permutation of it, and
for the same reason the orbit closure of the order is the space of all linear orders.

## Main results

* `Equiv.Perm.isUniversalMinimalFlow_linearOrders`: **the Glasner–Weiss theorem**, the universal
  minimal flow of the permutation group of a countably infinite discrete set is the space of its
  linear orders.

## References

* E. Glasner and B. Weiss, *Minimal actions of the group `S(ℤ)` of permutations of the integers*,
  Geom. Funct. Anal. 12 (2002), 964–988.
* A. S. Kechris, V. G. Pestov and S. Todorčević, *Fraïssé limits, Ramsey theory, and topological
  dynamics of automorphism groups*, Geom. Funct. Anal. 15 (2005), Theorem 8.1.
-/

public section

open FirstOrder Language TauCeti TauCeti.BinRel

universe w

namespace Equiv.Perm

/-- **The Glasner–Weiss theorem.** For a countably infinite set `M` with the discrete topology, the
space of linear orders of `M` is the universal minimal flow of the permutation group `Equiv.Perm M`.
For `M = ℕ` this is the universal minimal flow of `S∞`. -/
theorem isUniversalMinimalFlow_linearOrders (M : Type w) [Countable M] [Infinite M]
    [TopologicalSpace M] [DiscreteTopology M] :
    IsUniversalMinimalFlow (Equiv.Perm M) (linearOrders M) := by
  -- transport the order of `ℚ` to `M`
  have := Encodable.ofCountable M
  have := Denumerable.ofEncodableOfInfinite M
  let e : M ≃ ℚ := (Denumerable.eqv M).trans (Denumerable.eqv ℚ).symm
  let _ : LinearOrder M := LinearOrder.lift' e e.injective
  let _ := Language.orderStructure M
  let _ := Language.orderStructure ℚ
  let _ := Language.emptyStructure (M := M)
  -- the order of `M` is defined as the order of `ℚ` through `e`
  let e' : M ≃o ℚ := ⟨e, Iff.rfl⟩
  have : M ⊨ Language.order.dlo := StrongHomClass.theory_model e'.symm
  have hM : Language.order.IsUltrahomogeneous M :=
    (isFraisseLimit_of_countable_nonempty_dlo M).ultrahomogeneous
  have hM' : (Language.empty.sum Language.order).IsUltrahomogeneous M :=
    isUltrahomogeneous_sum_iff.2 hM
  -- the automorphism group of the expansion is that of the order, which is extremely amenable
  have hR : EmbeddingRamsey ((Language.empty.sum Language.order).age M) := by
    refine (extremelyAmenable_autGroup_iff hM').1 ?_
    rw [autGroup_sum, autGroup_eq_top, top_inf_eq]
    exact hM.extremelyAmenable_autGroup_order
  have hO : HasOrderingProperty (Language.empty.autGroup M) (ofLT M) := by
    rw [autGroup_eq_top]
    exact hasOrderingProperty_top ofLT_mem_linearOrders
  have hX : (orbitClosure (Language.empty.autGroup M) (ofLT M) : Set (BinRel M)) =
      linearOrders M := by
    rw [autGroup_eq_top]
    exact orbitClosure_top_eq_linearOrders ofLT_mem_linearOrders
  exact ((hR.isUniversalMinimalFlow_orbitClosure_iff hM').2 hO).of_continuousMulEquiv
    (autGroupEquivPerm Language.empty M)
    ((Homeomorph.refl _).subtype fun x => by
      rw [← SetLike.mem_coe, hX, SetLike.mem_coe, Homeomorph.refl_apply, id_eq])
    fun g x => Subtype.ext (by simp [Subgroup.smul_def])

end Equiv.Perm
