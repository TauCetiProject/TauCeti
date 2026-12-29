/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Closure
public import TauCeti.AlgebraicGeometry.GroupScheme.IdentityComponent
public import TauCeti.GroupTheory.Divisible.Basic

/-!
# The identity component of the closure of a subgroup of points

Let `G` be a group scheme locally of finite type over a perfect field and let `H` be a subgroup of
rational points of `G` whose reduced Zariski closure has finitely many connected components. The
rational points of the identity component of that closure have finite index in those of the closure,
so for some `n > 0` the `n`-th power of every point of `H` factors through the identity component.

If moreover every point of `H` is an `n`-th power of a point of `H` for every `n > 0`
(`Subgroup.IsRootable`), then every point of `H` factors through the identity component. Hence the
Zariski closure of `H` is connected: it is the image of the identity component of the closure. This
is the argument of Milne, *Abelian Varieties* (2022), §12, in the lemma on torsion density.

## Main results

* `ClosedSubgroupScheme.exists_pos_forall_exists_comp_identityComponentι_ofPointSubgroup_eq_pow`:
  for some `n > 0`, the `n`-th power of every point of `H` factors through the identity component of
  its closure.
* `ClosedSubgroupScheme.comp_identityComponentι_ofPointSubgroup_mem`: if `H` contains the rational
  points of its closure, it contains those of the identity component.
* `ClosedSubgroupScheme.exists_comp_identityComponentι_ofPointSubgroup_of_isRootable`:
  if `H` is rootable, every point of `H` factors through the identity component of its closure.
* `ClosedSubgroupScheme.image_range_identityComponentι_ofPointSubgroup_of_isRootable`:
  if `H` is rootable, the closure of `H` is the image of the identity component of the closure.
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

omit [Finite (ConnectedComponents ((ofPointSubgroup H).val : Grp (Over (Spec (.of K)))).X.left)] in
/-- If `H` contains every rational point of its closure, then every rational point of the identity
component of the reduced closure of `H` lies in `H`. -/
theorem comp_identityComponentι_ofPointSubgroup_mem
    (hH : ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ G.X,
      Over.pointValue x ∈ closure (Over.pointValue '' (H : Set (𝟙_ _ ⟶ G.X))) → x ∈ H)
    (q : 𝟙_ (Over (Spec (.of K))) ⟶
      ((ofPointSubgroup H).val : Grp (Over (Spec (.of K)))).identityComponent.X) :
    q ≫ ((ofPointSubgroup H).val : Grp (Over (Spec (.of K)))).identityComponentι.hom.hom ≫
      (ofPointSubgroup H).val.arrow.hom.hom ∈ H :=
  hH _ ((exists_comp_ofPointSubgroup_arrow_iff H).1 ⟨q ≫ _, Category.assoc _ _ _⟩)

variable (H) in
/-- If the reduced closure of `H` has finitely many connected components, then there is `n > 0` such
that the `n`-th power of every point of `H` factors through the identity component of that
closure. -/
theorem exists_pos_forall_exists_comp_identityComponentι_ofPointSubgroup_eq_pow :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ H,
      ∃ q, q ≫ ((ofPointSubgroup H).val : Grp (Over (Spec (.of K)))).identityComponentι.hom.hom ≫
        (ofPointSubgroup H).val.arrow.hom.hom = x ^ n := by
  let P : Grp (Over (Spec (.of K))) := (ofPointSubgroup H).val
  -- The rational points of the identity component have finite index in those of the closure.
  refine ⟨P.identityComponentPoints.index,
    Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun x hx ↦ ?_⟩
  obtain ⟨q, rfl⟩ := (exists_comp_ofPointSubgroup_arrow_iff H).2 (subset_closure ⟨x, hx, rfl⟩)
  obtain ⟨r, hr⟩ := (Grp.mem_identityComponentPoints_iff _).1
    (P.identityComponentPoints.pow_index_mem q)
  exact ⟨r, by rw [reassoc_of% hr, MonObj.pow_comp]⟩

/-- Let `H` be a rootable subgroup of rational points of `G`. If the reduced closure of `H` has
finitely many connected components, then every point of `H` factors through the identity component
of that closure. -/
theorem exists_comp_identityComponentι_ofPointSubgroup_of_isRootable
    (hH : H.IsRootable)
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ G.X} (hx : x ∈ H) :
    ∃ q, q ≫ ((ofPointSubgroup H).val : Grp (Over (Spec (.of K)))).identityComponentι.hom.hom ≫
      (ofPointSubgroup H).val.arrow.hom.hom = x := by
  obtain ⟨n, hn, h⟩ := exists_pos_forall_exists_comp_identityComponentι_ofPointSubgroup_eq_pow H
  obtain ⟨y, hy, rfl⟩ := Subgroup.isRootable_def.1 hH n hn.ne' _ hx
  exact h y hy

/-- Let `H` be a rootable subgroup of rational points of `G`. If the reduced closure of `H` has
finitely many connected components, then the Zariski closure of `H` is connected: it is the image of
the identity component of the reduced closure. -/
theorem image_range_identityComponentι_ofPointSubgroup_of_isRootable
    (hH : H.IsRootable) :
    (ofPointSubgroup H).val.arrow.hom.hom.left ''
        Set.range ((ofPointSubgroup H).val :
          Grp (Over (Spec (.of K)))).identityComponentι.hom.hom.left =
      closure (Over.pointValue '' (H : Set (𝟙_ (Over (Spec (.of K))) ⟶ G.X))) := by
  refine subset_antisymm ((Set.image_subset_range _ _).trans
    (range_ofPointSubgroup_arrow H).subset) (closure_minimal ?_ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, rfl⟩ := exists_comp_identityComponentι_ofPointSubgroup_of_isRootable hH hx
    exact ⟨_, ⟨Over.pointValue q, rfl⟩, rfl⟩
  · rw [← Set.range_comp]
    exact (IsClosedImmersion.isClosedEmbedding
      (((ofPointSubgroup H).val : Grp (Over (Spec (.of K)))).identityComponentι.hom.hom.left ≫
        (ofPointSubgroup H).val.arrow.hom.hom.left)).isClosed_range

end TauCeti.ClosedSubgroupScheme
