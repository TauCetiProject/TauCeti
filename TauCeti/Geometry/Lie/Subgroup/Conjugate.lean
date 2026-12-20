/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.CartanChart
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra

import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Geometry.Lie.Subgroup.IdentityComponent
import TauCeti.Topology.Algebra.Group.Conjugacy
import TauCeti.Topology.Algebra.Group.Compact.Endomorphism

/-!
# Compact subgroups are not conjugate to proper subgroups of themselves

Let `K` be a compact subgroup of a finite-dimensional real Lie group `G` and let `g ∈ G`. If the
conjugate `g K g⁻¹` is contained in `K`, then it equals `K`
(`TauCeti.Lie.map_conj_eq_of_map_conj_le`), and likewise if it contains `K`
(`TauCeti.Lie.map_conj_eq_of_le_map_conj`). So a compact subgroup is never conjugate to a proper
subgroup of itself (`TauCeti.Lie.eq_of_le_of_map_conj_eq_map_conj`). Compactness is needed: in
the group of affine maps `x ↦ a x + b` of the line, conjugating the translations by integers by the
dilation `x ↦ 2 x` gives the translations by even integers.

This is the group-theoretic input of the orbit-type theory of proper actions: there the stabilizers
of nearby points are conjugate to subgroups of a given compact stabilizer `K`, and this lemma shows
that a nearby point fixed by all of `K` has stabilizer exactly `K`.

**Proof.** Write `K' = g K g⁻¹ ≤ K`. Its Lie algebra is the image of that of `K` under `Ad g`
(`TauCeti.Lie.lieSubalgebraOfSubgroup_map_conj`), so it has the same dimension, and being contained
in the Lie algebra of `K` it equals it. Hence `K'` is open in `K`
(`TauCeti.Lie.isOpen_subgroupOf_of_lieSubalgebraOfSubgroup_le`). Conjugation by `g` is then an
injective continuous endomorphism of the compact, locally connected group `K` with open range
`K'`, and such an endomorphism is onto (`MonoidHom.surjective_of_injective_of_isOpen_range`).

## Main results

* `TauCeti.Lie.isOpen_subgroupOf_map_conj_of_map_conj_le`: a conjugate of a closed subgroup `K`
  contained in `K` is open in `K`.
* `TauCeti.Lie.map_conj_eq_of_map_conj_le`: a compact subgroup containing its conjugate by `g`
  equals it.
* `TauCeti.Lie.map_conj_eq_of_le_map_conj`: a compact subgroup contained in its conjugate by `g`
  equals it.
* `TauCeti.Lie.eq_of_le_of_map_conj_eq_map_conj`: a subgroup of a compact subgroup `K` with a
  conjugate equal to a conjugate of `K` is `K`.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter II
  (a compact Lie group is not conjugate to a proper subgroup of itself, as used for isotropy
  groups near an orbit).
-/

public section

namespace TauCeti.Lie

open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

include I in
/-- **A conjugate contained in a closed subgroup is open in it.** If `K` is a closed subgroup of a
finite-dimensional real Lie group and `g K g⁻¹ ≤ K`, then `g K g⁻¹` is an open subgroup of `K`. -/
theorem isOpen_subgroupOf_map_conj_of_map_conj_le {K : Subgroup G} (hK : IsClosed (K : Set G))
    (g : G) (hle : K.map (MulAut.conj g).toMonoidHom ≤ K) :
    IsOpen ((K.map (MulAut.conj g).toMonoidHom).subgroupOf K : Set K) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set K' := K.map (MulAut.conj g).toMonoidHom
  have hK'c : IsClosed (K' : Set G) := Subgroup.isClosed_map_conj hK g
  -- The Lie algebra of `K'` is the image of that of `K` under `Ad g`, so it is that of `K`.
  have hfin : Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) K') =
      Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) K) :=
    ((Ad (I := I) g).ofSubalgebras _ _
      (lieSubalgebraOfSubgroup_map_conj (I := I) g).symm).toLinearEquiv.finrank_eq.symm
  refine isOpen_subgroupOf_of_lieSubalgebraOfSubgroup_le (I := I) hK'c hK ?_
  exact (Submodule.eq_of_le_of_finrank_eq
    (S₁ := (lieSubalgebraOfSubgroup (I := I) K').toSubmodule)
    (S₂ := (lieSubalgebraOfSubgroup (I := I) K).toSubmodule)
    (lieSubalgebraOfSubgroup_mono (I := I) hle) hfin).ge

include I in
/-- **A compact subgroup containing a conjugate of itself equals that conjugate.** If `K` is a
compact subgroup of a finite-dimensional real Lie group and `g K g⁻¹ ≤ K`, then `g K g⁻¹ = K`. -/
theorem map_conj_eq_of_map_conj_le {K : Subgroup G} (hK : IsCompact (K : Set G)) (g : G)
    (hle : K.map (MulAut.conj g).toMonoidHom ≤ K) : K.map (MulAut.conj g).toMonoidHom = K := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  set K' := K.map (MulAut.conj g).toMonoidHom with hK'_def
  have hopen : IsOpen (K'.subgroupOf K : Set K) :=
    isOpen_subgroupOf_map_conj_of_map_conj_le (I := I) hK.isClosed g hle
  -- Conjugation by `g` as an injective continuous endomorphism of `K`, with range `K'`.
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : LocallyConnectedSpace K := by
    have := Subgroup.locallyPathConnectedSpace_of_isClosed I hK.isClosed
    infer_instance
  set f := (MulAut.conj g).toMonoidHom.domRestrict K
  have hfK : f.range ≤ K := by rwa [MonoidHom.domRestrict_range]
  let φ : K →* K := f.codRestrict K fun k ↦ hfK ⟨k, rfl⟩
  have hφinj : Function.Injective φ := (MonoidHom.injective_codRestrict _ _ _).mpr
    ((MulAut.conj g).injective.comp Subtype.val_injective)
  have hφcont : Continuous φ := by
    -- `f k` unfolds to `g * k * g⁻¹`.
    exact ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _
  have hrange : φ.range = K'.subgroupOf K := by
    rw [hK'_def, ← MonoidHom.domRestrict_range, MonoidHom.subgroupOf_range_eq_of_le _ hfK]
  -- An injective continuous endomorphism with open range of a compact Lie group is onto.
  have hsurj := φ.surjective_of_injective_of_isOpen_range hφcont hφinj (hrange ▸ hopen)
  refine le_antisymm hle fun k hk ↦ ?_
  obtain ⟨a, ha⟩ := hsurj ⟨k, hk⟩
  exact ⟨a, a.property, congrArg Subtype.val ha⟩

include I in
/-- **A compact subgroup contained in a conjugate of itself equals that conjugate.** If `K` is a
compact subgroup of a finite-dimensional real Lie group and `K ≤ g K g⁻¹`, then `g K g⁻¹ = K`. -/
theorem map_conj_eq_of_le_map_conj {K : Subgroup G} (hK : IsCompact (K : Set G)) (g : G)
    (hle : K ≤ K.map (MulAut.conj g).toMonoidHom) : K.map (MulAut.conj g).toMonoidHom = K := by
  -- Conjugating back by `g⁻¹` gives `g⁻¹ K g ≤ K`, hence `g⁻¹ K g = K`.
  have hle' : K.map (MulAut.conj g⁻¹).toMonoidHom ≤ K := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk, rfl⟩ := hle hx
    simpa [mul_assoc] using hk
  have heq := map_conj_eq_of_map_conj_le (I := I) hK g⁻¹ hle'
  refine le_antisymm (fun _ ⟨k, hk, hgk⟩ ↦ ?_) hle
  rw [← heq] at hk
  obtain ⟨k', hk', rfl⟩ := hk
  rw [← hgk]
  simpa [mul_assoc] using hk'

include I in
/-- **A compact subgroup is conjugate to no proper subgroup of itself.** If `L ≤ K` for a compact
subgroup `K` of a finite-dimensional real Lie group, and `g L g⁻¹ = g' K g'⁻¹` for some `g, g'`,
then `L = K`. -/
theorem eq_of_le_of_map_conj_eq_map_conj {K L : Subgroup G} (hK : IsCompact (K : Set G))
    (hLK : L ≤ K) {g g' : G}
    (h : L.map (MulAut.conj g).toMonoidHom = K.map (MulAut.conj g').toMonoidHom) : L = K := by
  -- `L` is the conjugate of `K` by `g⁻¹ g'`, which is contained in `K`, hence equal to it.
  have hL : L = K.map (MulAut.conj (g⁻¹ * g')).toMonoidHom := by
    have h' := congrArg (fun S : Subgroup G ↦ S.map (MulAut.conj g⁻¹).toMonoidHom) h
    simp only [Subgroup.map_conj_map_conj, inv_mul_cancel, map_one] at h'
    rw [MulAut.one_def, MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_refl, Subgroup.map_id]
      at h'
    rwa [MulEquiv.toMonoidHom_eq_coe]
  exact hL.trans (map_conj_eq_of_map_conj_le (I := I) hK _ (hL ▸ hLK))

end TauCeti.Lie
