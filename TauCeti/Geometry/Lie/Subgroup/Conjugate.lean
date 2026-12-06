/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.CartanChart
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra

import TauCeti.Geometry.Lie.Subgroup.IdentityComponent
import TauCeti.Topology.Algebra.Group.Compact.Endomorphism

/-!
# Compact subgroups are not conjugate to proper subgroups of themselves

Let `K` be a compact subgroup of a finite-dimensional real Lie group `G` and let `g ∈ G`. If the
conjugate `g K g⁻¹` is contained in `K`, then it equals `K`
(`TauCeti.Lie.map_conj_eq_of_map_conj_le`), and likewise if it contains `K`
(`TauCeti.Lie.map_conj_eq_of_le_map_conj`). So a compact subgroup is never conjugate to a proper
subgroup of itself. Compactness is needed: in the group of affine maps `x ↦ a x + b` of the line,
conjugating the translations by integers by the dilation `x ↦ 2 x` gives the translations by even
integers.

This is the group-theoretic input of the orbit-type theory of proper actions: there the stabilizers
of nearby points are conjugate to subgroups of a given compact stabilizer `H`, and this lemma shows
that a nearby point fixed by all of `H` has stabilizer exactly `H`.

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
finite-dimensional real Lie group and `g K g⁻¹ ≤ K`, then `g K g⁻¹` is an open subgroup of `K`: its
Lie algebra is the image of that of `K` under `Ad g`, of the same dimension, so the two Lie algebras
agree. -/
theorem isOpen_subgroupOf_map_conj_of_map_conj_le {K : Subgroup G} (hK : IsClosed (K : Set G))
    (g : G) (hle : K.map (MulAut.conj g).toMonoidHom ≤ K) :
    IsOpen ((K.map (MulAut.conj g).toMonoidHom).subgroupOf K : Set K) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set K' := K.map (MulAut.conj g).toMonoidHom with hK'_def
  have hK'c : IsClosed (K' : Set G) := by
    rw [hK'_def, Subgroup.map_equiv_eq_comap_symm', Subgroup.coe_comap]
    refine hK.preimage ((show Continuous fun x : G ↦ g⁻¹ * x * g by fun_prop).congr fun x ↦ ?_)
    simp [MulAut.conj_symm_apply]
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
  have hconj : ⇑(MulAut.conj g).toMonoidHom = fun x : G ↦ g * x * g⁻¹ :=
    funext fun x ↦ by simp
  have hopen : IsOpen (K'.subgroupOf K : Set K) :=
    isOpen_subgroupOf_map_conj_of_map_conj_le (I := I) hK.isClosed g hle
  -- Conjugation by `g` as an injective continuous endomorphism of `K`, with range `K'`.
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : LocallyConnectedSpace K := by
    have := Subgroup.locallyPathConnectedSpace_of_isClosed I hK.isClosed
    infer_instance
  have hmem (k : K) : g * (k : G) * g⁻¹ ∈ K := by
    simpa using hle ⟨k, k.property, rfl⟩
  let φ : K →* K :=
    { toFun k := ⟨g * k * g⁻¹, hmem k⟩
      map_one' := by ext; simp
      map_mul' a b := by ext; simp [mul_assoc] }
  have hφinj : Function.Injective φ := fun a b hab ↦ by
    have h : g * (a : G) * g⁻¹ = g * b * g⁻¹ := congrArg Subtype.val hab
    exact Subtype.ext (by simpa using h)
  have hφcont : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hrange : φ.range = K'.subgroupOf K := by
    ext k
    simp only [MonoidHom.mem_range, Subgroup.mem_subgroupOf, hK'_def, Subgroup.mem_map, hconj]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.property, rfl⟩
    · rintro ⟨a, ha, hak⟩
      exact ⟨⟨a, ha⟩, Subtype.ext hak⟩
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

end TauCeti.Lie
