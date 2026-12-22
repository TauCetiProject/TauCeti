/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.OrbitType
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra

import TauCeti.Geometry.Lie.Subgroup.Conjugate
import TauCeti.Geometry.Lie.Subgroup.DescendingChain
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Compact stabilizers of actions of Lie groups

Let a finite-dimensional real Lie group `G` act on a set `M`. Nothing is assumed about `M`; the
results below only use that the stabilizers in question are compact, as they are for a proper
action.

* **Induction on orbit types.** If every stabilizer is compact, strict subconjugacy of
  stabilizers is well-founded: there is no infinite sequence of points each of which has a
  translate whose stabilizer is strictly contained in that of the previous one
  (`TauCeti.Lie.wellFounded_exists_stabilizer_smul_lt`). This follows from the descending chain
  condition for compact subgroups (`ModelWithCorners.wellFoundedLT_isCompact`), and it allows
  proofs by induction on the orbit type of a point.
* **Rigidity of principal stabilizers.** A compact principal stabilizer `H`
  (`TauCeti.MulAction.IsPrincipalStabilizer`) is the stabilizer of every point whose stabilizer it
  contains (`TauCeti.MulAction.IsPrincipalStabilizer.stabilizer_eq_of_le`): if `G_y ≤ H`, then
  `H ≤ g G_y g⁻¹ ≤ g H g⁻¹` for some `g`, and a compact subgroup contained in a conjugate of itself
  equals it (`TauCeti.Lie.map_conj_eq_of_le_map_conj`). Hence a compact principal stabilizer is
  conjugate to every other principal stabilizer
  (`TauCeti.MulAction.IsPrincipalStabilizer.exists_map_conj_eq`).

Compactness is needed for the rigidity: the translations by `ℤ²` and by `ℤ × ½ℤ` are not
conjugate in the group `ℝ² ⋊ ℝ_{>0}` of translations and dilations of the plane, but each is
contained in a conjugate of the other, so both are principal stabilizers of the action on the
disjoint union of the two quotients.

## Main results

* `TauCeti.Lie.wellFounded_exists_stabilizer_smul_lt`: strict subconjugacy of compact stabilizers
  is well-founded.
* `TauCeti.MulAction.IsPrincipalStabilizer.stabilizer_eq_of_le`: a compact principal stabilizer is
  the stabilizer of every point whose stabilizer it contains.
* `TauCeti.MulAction.IsPrincipalStabilizer.exists_map_conj_eq`: a compact principal stabilizer is
  conjugate to every other principal stabilizer.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
  Chapter IV, § 3 (principal orbits).
* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Universitext, Springer, 2000, § 2.8
  (principal orbits of proper actions).
-/

public section

open MulAction
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {M : Type*} [MulAction G M]

namespace TauCeti.Lie

include I in
/-- **Strict subconjugacy of compact stabilizers is well-founded.** For an action of a
finite-dimensional real Lie group all of whose stabilizers are compact, there is no infinite
sequence of points each of which has a translate whose stabilizer is strictly contained in that of
the previous one. -/
theorem wellFounded_exists_stabilizer_smul_lt (hc : ∀ x : M, IsCompact (stabilizer G x : Set G)) :
    WellFounded fun y x : M ↦ ∃ g : G, stabilizer G (g • y) < stabilizer G x := by
  refine ⟨fun x ↦ ?_⟩
  suffices h : ∀ K : {K : Subgroup G // IsCompact (K : Set G)}, ∀ x : M,
      stabilizer G x = K.val → Acc (fun y x : M ↦ ∃ g : G, stabilizer G (g • y) < stabilizer G x) x
    from h ⟨_, hc x⟩ x rfl
  intro K
  induction K using (I.wellFoundedLT_isCompact G).induction with
  | _ K ih =>
  intro x hx
  refine Acc.intro x fun y ⟨g, hg⟩ ↦ ?_
  -- The translate `g • y` has a stabilizer smaller than `K`, and the relation only depends on the
  -- orbit of `y`.
  have hacc := ih ⟨_, hc (g • y)⟩ (Subtype.coe_lt_coe.mp (hg.trans_eq hx)) (g • y) rfl
  exact Acc.intro y fun z hz ↦ hacc.inv ((exists_stabilizer_smul_lt_smul_iff g).2 hz)

end TauCeti.Lie

namespace TauCeti.MulAction.IsPrincipalStabilizer

variable {H : Subgroup G}

include I in
/-- **Rigidity of compact principal stabilizers.** A compact principal stabilizer `H` of an action
of a finite-dimensional real Lie group is the stabilizer of every point whose stabilizer it
contains: if `G_y ≤ H`, then `H ≤ g G_y g⁻¹ ≤ g H g⁻¹` for some `g`, and a compact subgroup
contained in a conjugate of itself equals it. -/
theorem stabilizer_eq_of_le (hH : IsPrincipalStabilizer G M H) (hc : IsCompact (H : Set G))
    {y : M} (hle : stabilizer G y ≤ H) : stabilizer G y = H := by
  obtain ⟨a, ha⟩ := hH.exists_le_stabilizer_smul y
  rw [stabilizer_smul_eq_stabilizer_map_conj] at ha
  have hconj := Lie.map_conj_eq_of_le_map_conj (I := I) hc a (ha.trans (Subgroup.map_mono hle))
  refine Subgroup.map_injective (f := (MulAut.conj a).toMonoidHom) (MulAut.conj a).injective ?_
  exact (le_antisymm ((Subgroup.map_mono hle).trans hconj.le) ha).trans hconj.symm

include I in
/-- **Principal stabilizers are unique up to conjugacy.** Two principal stabilizers of an action of
a finite-dimensional real Lie group are conjugate if one of them is compact, as for a proper
action: a conjugate of the other one is contained in it, so it equals that conjugate by
`TauCeti.MulAction.IsPrincipalStabilizer.stabilizer_eq_of_le`. -/
theorem exists_map_conj_eq {H' : Subgroup G} (hH : IsPrincipalStabilizer G M H)
    (hH' : IsPrincipalStabilizer G M H') (hc : IsCompact (H : Set G)) :
    ∃ g : G, H.map (MulAut.conj g).toMonoidHom = H' := by
  obtain ⟨x, rfl⟩ := hH.exists_stabilizer_eq
  obtain ⟨x', rfl⟩ := hH'.exists_stabilizer_eq
  obtain ⟨a, ha⟩ := hH'.exists_le_stabilizer_smul x
  -- `G_(a⁻¹ • x') = a⁻¹ G_x' a ≤ a⁻¹ G_(a • x) a = G_x`.
  have hle : stabilizer G (a⁻¹ • x') ≤ stabilizer G x := by
    rw [stabilizer_smul_eq_stabilizer_map_conj, ← inv_smul_smul a x,
      stabilizer_smul_eq_stabilizer_map_conj a⁻¹ (a • x)]
    exact Subgroup.map_mono ha
  refine ⟨a, ?_⟩
  rw [← hH.stabilizer_eq_of_le I hc hle, ← stabilizer_smul_eq_stabilizer_map_conj, smul_inv_smul]

end TauCeti.MulAction.IsPrincipalStabilizer
