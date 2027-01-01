/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.FundamentalVectorField
public import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Analysis.Normed.Affine.Generic
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.Slice.FiniteIsotropy
import TauCeti.GroupTheory.GroupAction.Orbit.Normalizer
import TauCeti.LinearAlgebra.Submodule.Transversality
import TauCeti.Topology.Algebra.GroupAction.ConnectedComponents
import TauCeti.Topology.Algebra.GroupAction.SliceChart
import TauCeti.Topology.Separation.Quotient

/-!
# Actions preserving the orbits of a normal subgroup

Let a Lie group `G` act smoothly on a manifold `M`, and let `N` be a normal embedded Lie subgroup of
`G` acting properly with finite stabilizers. The orbit space `M ⧸ N` is then an orbifold on which
`G` acts. This file proves the identity principle for this action, stated on `M`: if the
stabilizers of `G` are compact and `M ⧸ N` is connected, an element `g ∈ G` which fixes a point `x`
and acts trivially on the normal space `T_x M ⧸ 𝔫 · x` of the orbit `N • x` maps every orbit of `N`
to itself (`TauCeti.smul_mem_orbit_of_normal`).

For `N = 1` this is the first-order identity principle
`TauCeti.smul_eq_self_of_mfderiv_eq_id`, which is proved with an invariant Riemannian metric. The
orbifold `M ⧸ N` has no such metric at hand, so the proof here uses slices. As `N` is normal, the
stabilizer `G_y` preserves the orbit directions `𝔫 · y`, so the slice for `N` at `y` can be chosen
equivariant under `G_y`, which acts linearly on it
(`ProperSMul.exists_equivariant_slice_of_isotropy_eq_bot`).

* If `g ∈ G_y` acts trivially on the slice at `y`, it preserves all `N`-orbits near `y`.
* Suppose that `y` is a limit of interior points of the set of points whose `N`-orbit `g`
  preserves. Then `g • y = k • y` with `k ∈ N`, and on a nonempty open subset of the slice the
  linear map `k⁻¹ g ∈ G_y` agrees at every point with one of the finitely many elements of `N_y`.
  So it agrees with one of them, `k'`, on the whole slice, and `k'⁻¹ k⁻¹ g` preserves all orbits
  near `y`. Hence `g` does.

So the interior of the set of points whose orbit is preserved by `g` is open and closed.

## Main results

* `TauCeti.mfderiv_smul_mem_orbitTangent_of_normal`: the differentials of the elements of `G_x`
  preserve the orbit directions `𝔫 · x` of a normal subgroup.
* `TauCeti.exists_mem_orbitTangent_mfderiv_smul_eq_add`: an element of `G_x` whose differential
  fixes a complement of `𝔫 · x` acts trivially on `T_x M ⧸ 𝔫 · x`.
* `TauCeti.eventually_smul_mem_orbit_of_normal`: an element of `G_x` acting trivially on
  `T_x M ⧸ 𝔫 · x` preserves the `N`-orbits near `x`.
* `TauCeti.smul_mem_orbit_of_normal_of_eventually`: an element of `G` preserving the `N`-orbits near
  one point preserves all `N`-orbits when `M ⧸ N` is connected.
* `TauCeti.smul_mem_orbit_of_normal`: an element of `G_x` acting trivially on `T_x M ⧸ 𝔫 · x`
  preserves all `N`-orbits when `M ⧸ N` is connected.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 2.4 (orbifolds as orbit
  spaces of actions with finite stabilizers).
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 2.
-/

public section

open Function Set Filter Manifold MulAction
open scoped ContDiff Manifold Topology Pointwise

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {N : Subgroup G} [N.Normal]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (d : Lie.EmbeddedLieSubgroupData I N F)

omit [FiniteDimensional ℝ E] in
/-- **Stabilizers preserve the orbit directions of a normal subgroup.** If `N` is normal in `G` and
`g` fixes `x`, then `dg_x` maps the orbit tangent space `𝔫 · x` into itself: `g • (n • y)` is
`(g n g⁻¹) • (g • y)`, so `dg_x` sends the value at `x` of the fundamental vector field of `ξ ∈ 𝔫`
to that of the image of `ξ` under the differential of conjugation by `g`. -/
theorem mfderiv_smul_mem_orbitTangent_of_normal {x : M} {g : G} (hg : g ∈ stabilizer G x) {v : E'}
    (hv : letI := d.chartedSpace
      haveI := d.lieGroup
      haveI := d.contMDiffSMul (I'' := I') (M := M)
      v ∈ (InfinitesimalAction.fundamental 𝓘(ℝ, F) N I' M).orbitTangent x) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.contMDiffSMul (I'' := I') (M := M)
    mfderiv I' I' (fun y : M ↦ g • y) x v ∈
      (InfinitesimalAction.fundamental 𝓘(ℝ, F) N I' M).orbitTangent x := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨ξ, rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ x).1 hv
  let φ : N →* N := (MulAut.conjNormal g).toMonoidHom
  have hφ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ φ := Lie.contMDiff_of_continuous_monoidHom φ
    (((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _)
  have horbit (y : M) : MDifferentiableAt 𝓘(ℝ, F) I' (fun n : N ↦ n • y) 1 :=
    ((ContMDiffSMul.contMDiff_smul (I := 𝓘(ℝ, F)) (I' := I') (n := ∞)).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have h := mfderiv_fundamentalVectorField_of_map_smul_monoidHom (I := 𝓘(ℝ, F)) φ
    (ContMDiffSMul.mdifferentiable_const_smul (I := I) (I' := I') (n := ∞) (by simp) g x)
    (horbit x) (horbit (g • x)) (hφ.mdifferentiableAt (by simp)) (fun n ↦ by
      simp [φ, Subgroup.smul_def, MulAut.conjNormal_apply, smul_smul]) ξ
  rw [InfinitesimalAction.fundamental_apply, h, mem_stabilizer_iff.1 hg,
    ← InfinitesimalAction.fundamental_apply]
  exact InfinitesimalAction.mem_orbitTangent _ x _

omit [FiniteDimensional ℝ E] in
/-- If `N` is normal in `G` and `dg_x`, for `g ∈ G_x`, fixes a complement of `𝔫 · x` pointwise, then
`g` acts trivially on the normal space `T_x M ⧸ 𝔫 · x`. -/
theorem exists_mem_orbitTangent_mfderiv_smul_eq_add {x : M} {V : Submodule ℝ E'}
    (hV : letI := d.chartedSpace
      haveI := d.lieGroup
      haveI := d.contMDiffSMul (I'' := I') (M := M)
      IsCompl ((InfinitesimalAction.fundamental 𝓘(ℝ, F) N I' M).orbitTangent x) V)
    {g : G} (hg : g ∈ stabilizer G x)
    (hgV : ∀ v : V, mfderiv I' I' (fun y : M ↦ g • y) x (v : E') = (v : E'))
    (v : TangentSpace I' x) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.contMDiffSMul (I'' := I') (M := M)
    ∃ w ∈ (InfinitesimalAction.fundamental 𝓘(ℝ, F) N I' M).orbitTangent x,
      mfderiv I' I' (fun y : M ↦ g • y) x v = v + w := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  -- The tangent spaces at `x` and `g • x` are both the model space `E'`.
  exact Submodule.exists_mem_apply_eq_add_of_isCompl (f := (mfderiv I' I' (fun y : M ↦ g • y) x :
    E' →L[ℝ] E')) hV (fun _ hw ↦ mfderiv_smul_mem_orbitTangent_of_normal d hg hw)
    (fun u hu ↦ hgV ⟨u, hu⟩) v

variable [I'.Boundaryless] [ProperSMul N M]

include d in
/-- The slice at `x` for the action of `N`, equivariant under the compact stabilizer `G_x`
(`ProperSMul.exists_equivariant_slice_of_isotropy_eq_bot` for the inclusion of `N`). An element of
`G_x` acting trivially on `T_x M ⧸ 𝔫 · x` acts trivially on the slice, since the slice is modelled
on a complement `V` of `𝔫 · x`. -/
private theorem exists_slice_of_normal {x : M} (hx : IsCompact (stabilizer G x : Set G))
    (hfin : (stabilizer N x : Set N).Finite) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.contMDiffSMul (I'' := I') (M := M)
    ∃ (V : Submodule ℝ E') (ρ : ContRepresentation ℝ (stabilizer G x) V) (σ : V → M) (U : Set V),
      IsCompl ((InfinitesimalAction.fundamental 𝓘(ℝ, F) N I' M).orbitTangent x) V ∧
      (∀ g v, (ρ g v : E') = mfderiv I' I' (fun y : M ↦ (g : G) • y) x (v : E')) ∧
      (∀ g : stabilizer G x, (∀ v : TangentSpace I' x,
        ∃ w ∈ (InfinitesimalAction.fundamental 𝓘(ℝ, F) N I' M).orbitTangent x,
          mfderiv I' I' (fun y : M ↦ (g : G) • y) x v = v + w) → ∀ v, ρ g v = v) ∧
      IsOpen U ∧ 0 ∈ U ∧ σ 0 = x ∧ ContinuousOn σ U ∧
      IsLocalHomeomorphOn (fun p : N × V ↦ p.1 • σ p.2) (univ ×ˢ U) ∧
      (∀ g, ∀ v ∈ U, ρ g v ∈ U ∧ σ (ρ g v) = (g : G) • σ v) ∧
      ∀ k : N, ∀ v ∈ U, ∀ w ∈ U,
        k • σ v = σ w ↔ ∃ hk : (k : G) ∈ stabilizer G x, ρ ⟨k, hk⟩ v = w := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : Finite (stabilizer N x) := hfin.to_subtype
  obtain ⟨V, ρ, σ, U, -, hV, hρ, hU, h0U, hσ0, -, hσ, hloc, hequiv, hiff⟩ :=
    ProperSMul.exists_equivariant_slice_of_isotropy_eq_bot (IK := 𝓘(ℝ, F)) (I' := I') I N.subtype
      (fun _ _ ↦ rfl) (Lie.isotropy_eq_bot_of_totallyDisconnectedSpace_stabilizer x) hx
      fun g hg _ hv ↦ mfderiv_smul_mem_orbitTangent_of_normal d hg hv
  exact ⟨V, ρ, σ, U, hV, hρ, fun g hd v ↦ Submodule.eq_of_exists_mem_add hV.disjoint
    (hρ g v ▸ hd (v : E')), hU, h0U, hσ0, hσ.continuousOn, hloc.isLocalHomeomorphOn, hequiv, hiff⟩

include d in
/-- **Elements with trivial normal differential preserve nearby orbits.** Let `N` be a normal
subgroup of `G` acting properly, and let `x` be a point with compact stabilizer in `G` and finite
stabilizer in `N`. If `g ∈ G_x` acts trivially on `T_x M ⧸ 𝔫 · x`, then `g` maps the `N`-orbit of
every point near `x` to itself. -/
theorem eventually_smul_mem_orbit_of_normal {x : M} (hx : IsCompact (stabilizer G x : Set G))
    (hfin : (stabilizer N x : Set N).Finite) {g : G} (hg : g ∈ stabilizer G x)
    (hd : letI := d.chartedSpace
      haveI := d.lieGroup
      haveI := d.contMDiffSMul (I'' := I') (M := M)
      ∀ v : TangentSpace I' x,
        ∃ w ∈ (InfinitesimalAction.fundamental 𝓘(ℝ, F) N I' M).orbitTangent x,
          mfderiv I' I' (fun y : M ↦ g • y) x v = v + w) :
    ∀ᶠ y in 𝓝 x, g • y ∈ orbit N y := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  obtain ⟨V, ρ, σ, U, -, -, hρg, hU, h0U, hσ0, -, hloc, hequiv, -⟩ :=
    exists_slice_of_normal (I' := I') d hx hfin
  -- The translates of the slice by `N` cover a neighbourhood of `x`, and `g` fixes the slice.
  have hnhds := hloc.map_nhds_eq (x := ((1 : N), (0 : V))) ⟨mem_univ _, h0U⟩
  dsimp only at hnhds
  rw [one_smul, hσ0] at hnhds
  rw [← hnhds, eventually_map]
  filter_upwards [continuousAt_snd.preimage_mem_nhds (hU.mem_nhds h0U)] with p hp
  rw [smul_smul_mem_orbit_iff (N.normalizer_eq_top ▸ Subgroup.mem_top g),
    ← (hequiv ⟨g, hg⟩ p.2 hp).2, hρg ⟨g, hg⟩ hd]
  exact mem_orbit_self _

include d I' in
/-- The interior of the set of points whose `N`-orbit is preserved by `g` is closed. -/
private theorem isClosed_interior_setOf_smul_mem_orbit
    (hG : ∀ x : M, IsCompact (stabilizer G x : Set G))
    (hfin : ∀ x : M, (stabilizer N x : Set N).Finite) (g : G) :
    IsClosed (interior {y : M | g • y ∈ orbit N y}) := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set Z := {y : M | g • y ∈ orbit N y}
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  obtain ⟨V, ρ, σ, U, hV, hρ, -, hU, h0U, hσ0, hσ, hloc, hequiv, hiff⟩ :=
    exists_slice_of_normal (I' := I') d (hG y) (hfin y)
  -- `Z` is closed, since the orbit space of the proper action of `N` is Hausdorff.
  have hZc : IsClosed Z := (orbitRel N M).isClosed_setOf_rel_of_t2Space_quotient.preimage
    ((ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') (n := ∞) g).continuous.prodMk
      continuous_id)
  obtain ⟨k, hk⟩ := mem_orbit_iff.1 (closure_minimal interior_subset hZc hy : g • y ∈ orbit N y)
  have hg' : (k : G)⁻¹ * g ∈ stabilizer G y := by
    rw [mem_stabilizer_iff, mul_smul, ← hk, Subgroup.smul_def, inv_smul_smul]
  -- The translates of the slice by `N` cover a neighbourhood of `y`, so the slice meets the
  -- interior of `Z`.
  obtain ⟨u, huU, huZ⟩ : ∃ u ∈ U, σ u ∈ interior Z := by
    obtain ⟨n, u, hu, hz⟩ :=
      MulAction.exists_smul_mem_of_mem_closure hloc h0U (hU.mem_nhds h0U) (hσ0 ▸ hy)
    have hpre : (n • ·) ⁻¹' Z = Z := Set.ext fun z ↦
      smul_smul_mem_orbit_iff (N.normalizer_eq_top ▸ Subgroup.mem_top g) n z
    exact ⟨u, hu, mem_interior_iff_mem_nhds.2 (hpre ▸
      (continuous_const_smul n).continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hz))⟩
  -- On an open subset of the slice, `k⁻¹ g` moves each point as one of finitely many elements of
  -- `N` does, so it acts on the whole slice as one element `k'` of `N` does.
  have : Finite (stabilizer N y) := (hfin y).to_subtype
  obtain ⟨k', hk'⟩ := LinearMap.exists_eq_of_forall_mem_exists_eq (ρ ⟨_, hg'⟩).toLinearMap
    (fun k' : stabilizer N y ↦ (ρ ⟨((k' : N) : G), k'.property⟩).toLinearMap)
    (inter_mem (hU.mem_nhds huU) ((hσ.continuousAt (hU.mem_nhds huU)).preimage_mem_nhds
      (isOpen_interior.mem_nhds huZ))) fun v ⟨hv, hvZ⟩ ↦ by
        obtain ⟨n, hn⟩ := mem_orbit_iff.1 (interior_subset (s := Z) hvZ)
        have hv' := hequiv ⟨_, hg'⟩ v hv
        obtain ⟨hs, h⟩ := (hiff (k⁻¹ * n) v hv _ hv'.1).1 (by
          rw [hv'.2, mul_smul, hn, Subgroup.smul_def, mul_smul, Subgroup.coe_inv])
        exact ⟨⟨k⁻¹ * n, hs⟩, h.symm⟩
  -- So `k'⁻¹ k⁻¹ g` acts trivially on the slice, hence preserves every nearby orbit of `N`.
  have hmem : ((k' : N) : G)⁻¹ * ((k : G)⁻¹ * g) ∈ stabilizer G y :=
    mul_mem (inv_mem k'.property) hg'
  have hmul : (⟨_, hmem⟩ : stabilizer G y) = ⟨_, k'.property⟩⁻¹ * ⟨_, hg'⟩ :=
    Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_inv])
  have hone : ρ ⟨_, hmem⟩ = 1 := by
    rw [hmul, map_mul, ContinuousLinearMap.coe_injective hk', ← map_mul, inv_mul_cancel, map_one]
  have hd := exists_mem_orbitTangent_mfderiv_smul_eq_add d hV hmem fun v ↦ by
    rw [← hρ ⟨_, hmem⟩, hone, one_apply_eq_self]
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [eventually_smul_mem_orbit_of_normal d (hG y) (hfin y) hmem hd] with z hz
  rwa [inv_mul_smul_mem_orbit_iff, inv_mul_smul_mem_orbit_iff] at hz

include d I' in
/-- **The orbit identity principle for open sets.** Let a Lie group `G` act smoothly with compact
stabilizers on a manifold `M` without boundary, and let `N` be a normal embedded Lie subgroup which
acts properly with finite stabilizers and has connected orbit space `M ⧸ N`. If `g` maps the
`N`-orbit of every point near some point `x` to itself, then `g` maps every `N`-orbit to itself. -/
theorem smul_mem_orbit_of_normal_of_eventually [PreconnectedSpace (orbitRel.Quotient N M)]
    (hG : ∀ x : M, IsCompact (stabilizer G x : Set G))
    (hfin : ∀ x : M, (stabilizer N x : Set N).Finite) {x : M} {g : G}
    (hg : ∀ᶠ y in 𝓝 x, g • y ∈ orbit N y) (y : M) : g • y ∈ orbit N y := by
  set Z := {y : M | g • y ∈ orbit N y}
  have hinv (n : N) : (n • ·) ⁻¹' interior Z = interior Z := by
    refine ((Homeomorph.smul n).preimage_interior Z).trans (congrArg interior ?_)
    exact Set.ext fun z ↦
      smul_smul_mem_orbit_iff (N.normalizer_eq_top ▸ Subgroup.mem_top g) n z
  have hxZ : x ∈ interior Z := mem_interior_iff_mem_nhds.2 hg
  -- The interior of `Z` is an invariant clopen set containing `x`, so it is everything.
  obtain he | hu := MulAction.preconnectedSpace_orbitRelQuotient_iff.1 inferInstance (interior Z)
    ⟨isClosed_interior_setOf_smul_mem_orbit (I' := I') d hG hfin g, isOpen_interior⟩
    fun n z hz ↦ (hinv n).symm.subset hz
  · exact absurd (he ▸ hxZ) (notMem_empty x)
  · exact interior_subset (s := Z) (hu ▸ mem_univ y)

/-- **The orbit identity principle.** Let a Lie group `G` act smoothly with compact stabilizers on a
manifold `M` without boundary, and let `N` be a normal embedded Lie subgroup which acts properly
with finite stabilizers and has connected orbit space `M ⧸ N`. If `g` fixes a point `x` and acts
trivially on the normal space `T_x M ⧸ 𝔫 · x` of the `N`-orbit of `x`, then `g` maps every `N`-orbit
to itself. -/
theorem smul_mem_orbit_of_normal [PreconnectedSpace (orbitRel.Quotient N M)]
    (hG : ∀ x : M, IsCompact (stabilizer G x : Set G))
    (hfin : ∀ x : M, (stabilizer N x : Set N).Finite) {x : M} {g : G} (hg : g ∈ stabilizer G x)
    (hd : letI := d.chartedSpace
      haveI := d.lieGroup
      haveI := d.contMDiffSMul (I'' := I') (M := M)
      ∀ v : TangentSpace I' x,
        ∃ w ∈ (InfinitesimalAction.fundamental 𝓘(ℝ, F) N I' M).orbitTangent x,
          mfderiv I' I' (fun y : M ↦ g • y) x v = v + w) (y : M) :
    g • y ∈ orbit N y :=
  smul_mem_orbit_of_normal_of_eventually (I' := I') d hG hfin
    (eventually_smul_mem_orbit_of_normal d (hG x) (hfin x) hg hd) y

end TauCeti
