/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.Prescribed

import TauCeti.Geometry.Lie.Representation
import TauCeti.Geometry.Lie.Subgroup.Conjugate
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice

/-!
# Orbit types of proper actions

Let a finite-dimensional real Lie group `G` act smoothly and properly on a finite-dimensional
manifold `M` without boundary. This file proves the two local facts about stabilizers on which the
decomposition of `M` by orbit types rests.

* **Nearby stabilizers are subconjugate.** Every point `x` has an open `G`-invariant
  neighbourhood `U` such that the stabilizer of every point of `U` is conjugate to a subgroup of
  the stabilizer `G_x`: each orbit through `U` meets the set of points `y` with `G_y ≤ G_x`
  (`ProperSMul.exists_isOpen_forall_exists_stabilizer_smul_le`).
* **Points of a given stabilizer are open in its fixed set.** If `G_x = K`, then every point `y`
  near `x` fixed by `K` has stabilizer exactly `K`
  (`ProperSMul.eventually_stabilizer_eq_of_le`). So the set `M_K = {y | G_y = K}` is open in the
  fixed-point set `M^K` of `K` (`ProperSMul.isOpen_preimage_setOf_stabilizer_eq`).

The sets `M_K`, and the orbit-type sets `M_(K) = G • M_K` of the points whose stabilizer is
conjugate to `K`, are the pieces of the orbit-type decomposition of `M` and of the stratification
of the orbit space `M ⧸ G`; for a Hamiltonian action the strata of the singular reduced spaces are
built from their intersections with the levels of the moment map.

**Proof.** Let `K = G_x`, compact by properness and a Lie group by the closed-subgroup theorem.
Take a complement `V` of the orbit tangent space `𝔤 · x` in `T_x M` invariant under the tangent
representation `k ↦ dk_x` of `K`
(`TauCeti.exists_isCompl_orbitTangent_contRepresentation_of_isCompact_stabilizer`).
This continuous representation of the Lie group `K` is smooth
(`ContRepresentation.contMDiff_apply`), so the slice theorem with prescribed linear slice
(`TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq`) gives a
smooth `K`-equivariant `ι : V → M` with `ι 0 = x` and a `K`-invariant open neighbourhood `W` of `0`
such that `[g, v] ↦ g • ι v` is a diffeomorphism from `G ×_K W` onto the open `G`-invariant set
`U = G • ι(W)`. If `h • ι v = ι v` with `v ∈ W`, then `[h, v]` and `[1, v]` have the same image, so
they are equal in `G ×_K W`, which forces `h ∈ K`. Hence `G_(ι v) ≤ K`
(`TauCeti.BalancedProduct.stabilizer_eq_map_subtype_stabilizer`), and every `y ∈ U` is a
translate `g • ι v`.

For the second statement, let `y` be near `x` with `K ≤ G_y`, where `K = G_x`. By the first, some
`g` has `g G_y g⁻¹ = G_(g • y) ≤ K`, so `g K g⁻¹ ≤ K`. A compact subgroup of a Lie group containing
a conjugate of itself equals that conjugate (`TauCeti.Lie.map_conj_eq_of_map_conj_le`), so
`g K g⁻¹ = K`, and then `g G_y g⁻¹ ≤ g K g⁻¹` gives `G_y ≤ K`.

## Main results

* `ProperSMul.exists_isOpen_forall_exists_stabilizer_smul_le`: an open invariant neighbourhood of
  `x` on which every stabilizer is conjugate to a subgroup of `G_x`.
* `ProperSMul.eventually_exists_stabilizer_smul_le`: the same as an eventual statement at `x`.
* `ProperSMul.eventually_stabilizer_eq_of_le`: near `x`, a point fixed by `G_x` has stabilizer
  `G_x`.
* `ProperSMul.isOpen_preimage_setOf_stabilizer_eq`: the points with stabilizer `K` form an open
  subset of the fixed-point set of `K`.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter II
  (tubes and slices, and the isotropy groups of points near an orbit).
* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Universitext, Springer, 2000, Chapter 2
  (proper actions, slices and orbit types).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, Section 2.
-/

public section

open Function Set Filter Manifold MulAction Module
open scoped ContDiff Manifold Topology

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section Proper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]

variable (I I')

include I I' in
/-- **Stabilizers of a proper action near a point are subconjugate to its stabilizer.** Every
point `x` of a proper smooth action of a finite-dimensional real Lie group has an open
`G`-invariant neighbourhood `U` such that every orbit through `U` contains a point whose
stabilizer is contained in `G_x`: the stabilizer of every point of `U` is conjugate to a subgroup
of `G_x`. -/
theorem _root_.ProperSMul.exists_isOpen_forall_exists_stabilizer_smul_le (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ (∀ g : G, ∀ y ∈ U, g • y ∈ U) ∧
      ∀ y ∈ U, ∃ g : G, stabilizer G (g • y) ≤ stabilizer G x := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  set K := stabilizer G x
  have hKc : IsCompact (K : Set G) := ProperSMul.isCompact_stabilizer x
  have : IsClosed (K : Set G) := hKc.isClosed
  -- The stabilizer is a compact Lie group, with the structure of the closed-subgroup theorem.
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hKc.isClosed
  let _ := d.chartedSpace
  have := d.lieGroup
  have : ContMDiffSMul 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) I ∞ K G :=
    d.contMDiffSMul
  -- A complement `V` of the orbit tangent space, with the restricted tangent representation.
  obtain ⟨V, ρV, hρV, hVc, hρVk⟩ :=
    exists_isCompl_orbitTangent_contRepresentation_of_isCompact_stabilizer (I' := I') I hKc
  -- `K` acts smoothly and linearly on `V` by `ρV`.
  let _ : DistribMulAction K V := DistribMulAction.compHom V ρV.toMonoidHom
  have : ContMDiffSMul 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) 𝓘(ℝ, V) ∞
      K V := ⟨ρV.contMDiff_apply hρV⟩
  -- The slice theorem for the linear slice `V ⊆ T_x M`.
  have hF : finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule =
      finrank ℝ ((InfinitesimalAction.fundamental I G I' M).isotropy x) :=
    Lie.finrank_lieSubalgebraOfSubgroup_stabilizer (I' := I') BoundarylessManifold.isInteriorPoint x
  let _ := BalancedProduct.rightTranslationChartedSpace K V I 𝓘(ℝ, V)
    (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  obtain ⟨ι, W, Φ, -, hι0, -, -, h0W, -, hΦ, hsource, htarget, -, -⟩ :=
    BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq (I := I)
      (K := K) (p := x) rfl hF V.subtypeL Subtype.val_injective
      ((Submodule.range_subtype V).symm ▸ hVc) fun k z ↦ hρVk k z
  refine ⟨Φ.target, Φ.open_target, ?_, ?_, ?_⟩
  · rw [htarget]
    exact ⟨1, 0, h0W, by rw [one_smul, hι0]⟩
  · rw [htarget]
    rintro g' _ ⟨g, z, hz, rfl⟩
    exact ⟨g' * g, z, hz, (mul_smul g' g (ι z)).symm⟩
  · -- A point `g • ι z` of the tube is carried by `g⁻¹` to `ι z`, whose stabilizer lies in `K`.
    have hinj : InjOn (BalancedProduct.liftRightTranslation ι)
        {y | ∃ g, ∃ z ∈ W, y = BalancedProduct.mk K (K.toRightTranslation g) z} :=
      hΦ ▸ hsource ▸ Φ.injOn
    rw [htarget]
    rintro _ ⟨g, z, hz, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    rw [inv_smul_smul, BalancedProduct.stabilizer_eq_map_subtype_stabilizer ι hinj hz]
    exact Subgroup.map_subtype_le _

include I I' in
/-- **Stabilizers of a proper action near a point are subconjugate to its stabilizer.** Near
every point `x` of a proper smooth action of a finite-dimensional real Lie group, the orbit of
every point contains a point whose stabilizer is contained in `G_x`. -/
theorem _root_.ProperSMul.eventually_exists_stabilizer_smul_le (x : M) :
    ∀ᶠ y in 𝓝 x, ∃ g : G, stabilizer G (g • y) ≤ stabilizer G x := by
  obtain ⟨U, hU, hxU, -, hstab⟩ :=
    ProperSMul.exists_isOpen_forall_exists_stabilizer_smul_le I I' (G := G) x
  exact eventually_of_mem (hU.mem_nhds hxU) hstab

include I I' in
/-- **Near a point, the points fixed by its stabilizer have the same stabilizer.** For a proper
smooth action of a finite-dimensional real Lie group, every point `y` near `x` with
`G_x ≤ G_y` has `G_y = G_x`. -/
theorem _root_.ProperSMul.eventually_stabilizer_eq_of_le (x : M) :
    ∀ᶠ y in 𝓝 x, stabilizer G x ≤ stabilizer G y → stabilizer G y = stabilizer G x := by
  filter_upwards [ProperSMul.eventually_exists_stabilizer_smul_le I I' (G := G) x]
    with y ⟨g, hg⟩ hle
  rw [stabilizer_smul_eq_stabilizer_map_conj] at hg
  -- `g G_x g⁻¹ ≤ g G_y g⁻¹ ≤ G_x`, so `g G_x g⁻¹ = G_x`.
  have hconj := Lie.map_conj_eq_of_map_conj_le (I := I)
    (ProperSMul.isCompact_stabilizer (G := G) x) g ((Subgroup.map_mono hle).trans hg)
  refine le_antisymm ?_ hle
  rw [← Subgroup.map_le_map_iff_of_injective (f := (MulAut.conj g).toMonoidHom)
    (MulAut.conj g).injective, hconj]
  exact hg

include I I' in
/-- **The points with a given stabilizer are open in its fixed set.** For a proper smooth action
of a finite-dimensional real Lie group and a subgroup `K`, the points whose stabilizer is exactly
`K` form an open subset of the set of points fixed by `K`. -/
theorem _root_.ProperSMul.isOpen_preimage_setOf_stabilizer_eq (K : Subgroup G) :
    IsOpen ((↑) ⁻¹' {y : M | stabilizer G y = K} : Set (fixedPoints K M)) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨y, hy⟩ (hyK : stabilizer G y = K)
  -- A point fixed by `K` has stabilizer containing `K`.
  have hfix (z : fixedPoints K M) : K ≤ stabilizer G (z : M) := fun k hk ↦
    mem_stabilizer_iff.mpr (z.property ⟨k, hk⟩)
  have h := (continuous_subtypeVal.tendsto (⟨y, hy⟩ : fixedPoints K M)).eventually
    (ProperSMul.eventually_stabilizer_eq_of_le I I' (G := G) y)
  filter_upwards [h] with z hz
  rw [mem_preimage, mem_ofPred_eq, hz (hyK ▸ hfix z), hyK]

end Proper

end TauCeti
