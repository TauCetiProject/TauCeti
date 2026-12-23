/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Closure
public import TauCeti.AlgebraicGeometry.GroupScheme.IdentityComponent

/-!
# The identity component of the closure of a divisible subgroup of points

Let `G` be a group scheme locally of finite type over a perfect field and let `H` be a subgroup of
rational points of `G` in which every point is an `n`-th power of a point of `H` for every `n > 0`.
If the reduced Zariski closure of `H` has finitely many connected components, then every point of
`H` factors through the identity component of that closure, since a divisible group has no proper
subgroup of finite index. Hence the Zariski closure of `H` is connected: it is the image of the
identity component of the closure. This is the argument of Milne, *Abelian Varieties* (2022), §12,
in the lemma on torsion density.

## Main results

* `ClosedSubgroupScheme.exists_comp_identityComponentι_ofPointSubgroup_of_forall_exists_pow_eq`:
  every point of `H` factors through the identity component of its closure.
* `ClosedSubgroupScheme.image_range_identityComponentι_ofPointSubgroup_of_forall_exists_pow_eq`:
  the closure of `H` is the image of the identity component of the closure.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped MonObj

namespace TauCeti.ClosedSubgroupScheme

universe u

variable {K : Type u} [Field K] [PerfectField K] {G : Grp (Over (Spec (.of K)))}
  [LocallyOfFiniteType G.X.hom] {H : Subgroup (𝟙_ (Over (Spec (.of K))) ⟶ G.X)}
  [Finite (ConnectedComponents ((ofPointSubgroup H).val : Grp (Over (Spec (.of K)))).X.left)]

/-- Let `H` be a subgroup of rational points of `G` in which every point is an `n`-th power of a
point of `H` for every `n > 0`. If the reduced closure of `H` has finitely many connected
components, then every point of `H` factors through the identity component of that closure. -/
theorem exists_comp_identityComponentι_ofPointSubgroup_of_forall_exists_pow_eq
    (hH : ∀ x ∈ H, ∀ n : ℕ, 0 < n → ∃ y ∈ H, y ^ n = x)
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ G.X} (hx : x ∈ H) :
    ∃ q, q ≫ ((ofPointSubgroup H).val : Grp (Over (Spec (.of K)))).identityComponentι.hom.hom ≫
      (ofPointSubgroup H).val.arrow.hom.hom = x := by
  let i := (ofPointSubgroup H).val.arrow.hom.hom
  have : Mono i := Over.mono_of_mono_left i
  -- Every point of `H` lifts to a rational point of the closure.
  have hlift (y) (hy : y ∈ H) : ∃ q, q ≫ i = y :=
    (exists_comp_ofPointSubgroup_arrow_iff H).2 (subset_closure ⟨y, hy, rfl⟩)
  obtain ⟨q, rfl⟩ := hlift x hx
  -- The lift of `x` is divisible among the rational points of the closure.
  have hq : q ∈ ((ofPointSubgroup H).val : Grp (Over (Spec (.of K)))).identityComponentPoints := by
    refine Grp.mem_identityComponentPoints_of_forall_exists_pow_eq _ fun n hn ↦ ?_
    obtain ⟨y, hy, hyx⟩ := hH _ hx n hn
    obtain ⟨r, rfl⟩ := hlift y hy
    refine ⟨r, (cancel_mono i).1 ?_⟩
    simpa only [IsMonHom.monoidHom_apply] using (map_pow (IsMonHom.monoidHom i _) r n).trans hyx
  obtain ⟨r, rfl⟩ := (Grp.mem_identityComponentPoints_iff _).1 hq
  exact ⟨r, (Category.assoc _ _ _).symm⟩

/-- Let `H` be a subgroup of rational points of `G` in which every point is an `n`-th power of a
point of `H` for every `n > 0`. If the reduced closure of `H` has finitely many connected
components, then the Zariski closure of `H` is connected: it is the image of the identity
component of the reduced closure. -/
theorem image_range_identityComponentι_ofPointSubgroup_of_forall_exists_pow_eq
    (hH : ∀ x ∈ H, ∀ n : ℕ, 0 < n → ∃ y ∈ H, y ^ n = x) :
    (ofPointSubgroup H).val.arrow.hom.hom.left ''
        Set.range ((ofPointSubgroup H).val :
          Grp (Over (Spec (.of K)))).identityComponentι.hom.hom.left =
      closure (Over.pointValue '' (H : Set (𝟙_ (Over (Spec (.of K))) ⟶ G.X))) := by
  refine subset_antisymm ((Set.image_subset_range _ _).trans
    (range_ofPointSubgroup_arrow H).subset) (closure_minimal ?_ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, rfl⟩ := exists_comp_identityComponentι_ofPointSubgroup_of_forall_exists_pow_eq hH hx
    exact ⟨_, ⟨Over.pointValue q, rfl⟩, rfl⟩
  · rw [← Set.range_comp]
    exact (IsClosedImmersion.isClosedEmbedding
      (((ofPointSubgroup H).val : Grp (Over (Spec (.of K)))).identityComponentι.hom.hom.left ≫
        (ofPointSubgroup H).val.arrow.hom.hom.left)).isClosed_range

end TauCeti.ClosedSubgroupScheme
