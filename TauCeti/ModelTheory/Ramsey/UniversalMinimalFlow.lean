/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.UniversalMinimalFlow
public import TauCeti.ModelTheory.AutGroup
public import TauCeti.ModelTheory.Order
public import TauCeti.ModelTheory.Ramsey.Basic
public import TauCeti.ModelTheory.Ramsey.OrderingProperty
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import TauCeti.ModelTheory.Fraisse.AutGroup
import TauCeti.ModelTheory.Ramsey.ExtremelyAmenable

/-!
# Universal minimal flows of automorphism groups

Let `M` be a relational structure with a linear order, such that the expansion of `M` by the order
is ultrahomogeneous and the finite ordered substructures of `M` have the embedding Ramsey property.
The automorphism group `G = L.autGroup M` of the structure without the order acts on the space of
binary relations on `M`. Kechris, Pestov and Todorčević show that the closure `X` of the orbit of
the order maps onto every minimal flow of `G`, so that it is a universal minimal flow of `G` when it
is minimal, that is, when the ordering property holds.

The reason is that the automorphism group `G'` of the expansion, the stabilizer of the order in `G`,
is extremely amenable. In a flow `Y` of `G` it fixes a point `y₀`, and the map `g • (<) ↦ g • y₀`
extends to `X`: if `g • (<)` and `h • (<)` agree on a finite set `F`, then ultrahomogeneity of the
expansion gives `u ∈ G'` for which `h u g⁻¹` fixes `F` pointwise.

Countability and ultrahomogeneity of `M` without the order are not needed.

## Main results

* `TauCeti.EmbeddingRamsey.exists_continuous_mulActionHom_orbitClosure`: every flow of `G` receives
  a continuous equivariant map from the orbit closure of the order.
* `TauCeti.EmbeddingRamsey.isUniversalMinimalFlow_orbitClosure_iff`: the orbit closure of the order
  is a universal minimal flow of `G` if and only if the ordering property holds.

## References

* A. S. Kechris, V. G. Pestov and S. Todorčević, *Fraïssé limits, Ramsey theory, and topological
  dynamics of automorphism groups*, Geom. Funct. Anal. 15 (2005), Theorems 7.4 and 7.5.
-/

public section

universe u v w x

open FirstOrder Language Pointwise Structure Topology

namespace TauCeti

variable {L : Language.{u, v}} [L.IsRelational] {M : Type w} [L.Structure M] [LinearOrder M]
  [Language.order.Structure M] [Language.order.OrderedStructure M]

/-- If the translates of the order by the automorphisms `g` and `h` of `M` agree on a finite set
`F`, then `g⁻¹ x ↦ h⁻¹ x`, `x ∈ F`, extends to an automorphism of the ordered structure. -/
private theorem exists_mem_autGroup_sum_order
    (hM : (L.sum Language.order).IsUltrahomogeneous M) {F : Finset M} {g h : L.autGroup M}
    (hgh : ∀ x ∈ F, ∀ y ∈ F, (g • BinRel.ofLT M) x y = (h • BinRel.ofLT M) x y) :
    ∃ σ ∈ (L.sum Language.order).autGroup M, ∀ x ∈ F, σ (g⁻¹ • x) = h⁻¹ • x := by
  have hle (x : M) (hx : x ∈ F) (y : M) (hy : y ∈ F) :
      h⁻¹ • x ≤ h⁻¹ • y ↔ g⁻¹ • x ≤ g⁻¹ • y := by
    have := hgh y hy x hx
    simp only [Subgroup.smul_def, BinRel.smul_apply, BinRel.ofLT_apply, decide_eq_decide] at this
    simpa [Subgroup.smul_def] using (not_congr this).symm
  have hrel {n : ℕ} (R : (L.sum Language.order).Relations n) (z : Fin n → M)
      (hz : ∀ i, z i ∈ g⁻¹ • (F : Set M)) :
      RelMap R ((fun x => (h⁻¹ * g) • x) ∘ z) ↔ RelMap R z := by
    choose y hyF hy using fun i => Set.mem_smul_set.1 (hz i)
    obtain rfl : (fun i => g⁻¹ • y i) = z := funext hy
    rcases R with R | R
    · simpa only [relMap_sumInl, Subgroup.smul_def, Equiv.Perm.smul_def, Function.comp_def] using
        mem_autGroup_iff_forall_relMap.1 (h⁻¹ * g).property R fun i => g⁻¹ • y i
    · cases R
      -- the only relation symbol of `Language.order` is the order symbol
      refine (relMap_leSymb (L := L.sum Language.order) _).trans
        (.trans ?_ (relMap_leSymb (L := L.sum Language.order) _).symm)
      simpa [mul_smul] using hle _ (hyF 0) _ (hyF 1)
  obtain ⟨σ, hσ, hσF⟩ := hM.exists_mem_autGroup_eqOn F.finite_toSet.smul_set
    (MulAction.injective (h⁻¹ * g)).injOn hrel
  refine ⟨σ, hσ, fun x hx => ?_⟩
  simpa [mul_smul] using hσF (Set.smul_mem_smul_set (a := g⁻¹) hx)

variable [TopologicalSpace M] [DiscreteTopology M]

/-- If the expansion of `M` by its order is ultrahomogeneous and its age has the embedding Ramsey
property, then the orbit closure of the order under the automorphism group of `M`, without the
order, has a continuous equivariant map to every flow of this group. -/
theorem EmbeddingRamsey.exists_continuous_mulActionHom_orbitClosure
    (hR : EmbeddingRamsey ((L.sum Language.order).age M))
    (hM : (L.sum Language.order).IsUltrahomogeneous M) (Y : Type x) [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [Nonempty Y] [MulAction (L.autGroup M) Y]
    [ContinuousSMul (L.autGroup M) Y] :
    ∃ π : orbitClosure (L.autGroup M) (BinRel.ofLT M) →[L.autGroup M] Y, Continuous π := by
  have hle : (L.sum Language.order).autGroup M ≤ L.autGroup M :=
    autGroup_sum.trans_le inf_le_left
  -- the automorphism group of the expansion, as a subgroup of that of `M`
  have hS : ExtremelyAmenable.{w, x}
      (((L.sum Language.order).autGroup M).subgroupOf (L.autGroup M)) :=
    (Subgroup.subgroupOfContinuousMulEquivOfLe hle).extremelyAmenable_iff.2
      (hR.extremelyAmenable_autGroup hM)
  refine (hS.exists_continuous_mulActionHom (dense_orbit_orbitClosure _ _) (fun s V hV => ?_)
    Y).imp fun _ => And.left
  obtain ⟨F, hF, hFV⟩ := (L.autGroup M).hasBasis_nhds_one_fixingSubgroup.mem_iff.1 hV
  lift F to Finset M using hF
  refine ⟨_, ((BinRel.isOpen_setOf_forall_apply_eq F (fun x => x) (s : BinRel M)).preimage
    continuous_subtypeVal).mem_nhds (by simp), fun g h hg hh => ?_⟩
  obtain ⟨σ, hσ, hσF⟩ := exists_mem_autGroup_sum_order hM (F := F) (g := g) (h := h)
    fun x hx y hy => by simpa using (hg x hx y hy).trans (hh x hx y hy).symm
  let u : L.autGroup M := ⟨σ, hle hσ⟩
  refine ⟨h * u * g⁻¹, hFV ((mem_fixingSubgroup_iff _).2 fun x hx => ?_), u⁻¹,
    inv_mem (Subgroup.mem_subgroupOf.2 hσ), by group⟩
  have hu : u • g⁻¹ • x = h⁻¹ • x := by simpa [u, Subgroup.smul_def] using hσF x hx
  rw [mul_smul, mul_smul, hu, smul_inv_smul]

/-- **The universal minimal flow of an automorphism group** (Kechris, Pestov and Todorčević,
Theorem 7.5). Let `M` be a relational structure with a linear order. If the expansion of `M` by the
order is ultrahomogeneous and its age has the embedding Ramsey property, then the orbit closure of
the order under the automorphism group of `M`, without the order, is a universal minimal flow of
this group if and only if the order has the ordering property. -/
theorem EmbeddingRamsey.isUniversalMinimalFlow_orbitClosure_iff
    (hR : EmbeddingRamsey ((L.sum Language.order).age M))
    (hM : (L.sum Language.order).IsUltrahomogeneous M) :
    IsUniversalMinimalFlow (L.autGroup M) (orbitClosure (L.autGroup M) (BinRel.ofLT M)) ↔
      BinRel.HasOrderingProperty (L.autGroup M) (BinRel.ofLT M) := by
  rw [← BinRel.isMinimal_orbitClosure_iff_hasOrderingProperty]
  refine ⟨fun h => h.isMinimal, fun _ => ?_⟩
  have : Nonempty (orbitClosure (L.autGroup M) (BinRel.ofLT M)) :=
    ⟨⟨_, self_mem_orbitClosure _ _⟩⟩
  exact .of_forall_exists_continuous fun Y _ _ _ _ _ _ _ =>
    hR.exists_continuous_mulActionHom_orbitClosure hM Y

end TauCeti
