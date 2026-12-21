/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType.Principal

import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Lie.Subgroup.Conjugate
import TauCeti.Geometry.Lie.Subgroup.DescendingChain
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# The principal orbit type theorem: principal stabilizers and connectedness

Let a finite-dimensional real Lie group `G` act smoothly and properly on a finite-dimensional
manifold `M` without boundary. The principal points of the action, near which the orbit type is
constant, form a dense open set (`ProperSMul.dense_principalPoints`). This file proves the second
half of the principal orbit type theorem: if the orbit space `M / G` is connected, all principal
points have the same orbit type `(H)`, the stabilizer of every point contains a conjugate of `H`,
and the principal orbits form a connected subset of `M / G`.

* **The principal orbits.** If `M / G` is preconnected, the orbits of the principal points form a
  preconnected subset of it (`ProperSMul.isPreconnected_image_quotientMk_principalPoints`), any two
  principal points have conjugate stabilizers
  (`ProperSMul.exists_stabilizer_smul_eq_of_mem_principalPoints`), and if `G` is connected as
  well, the principal points form a preconnected set (`ProperSMul.isPreconnected_principalPoints`).
* **Principal stabilizers.** A subgroup `H` of `G` is a *principal stabilizer*
  (`TauCeti.MulAction.IsPrincipalStabilizer`) if it is the stabilizer of a point and the stabilizer
  of every point contains a conjugate of `H`: its orbit type `(H)` is the smallest one. If `M / G`
  is connected, the stabilizer of a principal point is a principal stabilizer
  (`ProperSMul.exists_isPrincipalStabilizer`). For every action of `G`, a compact principal
  stabilizer is conjugate to every other one
  (`TauCeti.MulAction.IsPrincipalStabilizer.exists_map_conj_eq`). Compactness is needed: the
  translations by `ℤ²` and by `ℤ × ½ℤ` are not conjugate in the group `ℝ² ⋊ ℝ_{>0}` of translations
  and dilations of the plane, but each is contained in a conjugate of the other, so both are
  principal stabilizers of the action on the disjoint union of the two quotients.
* **The principal orbit type.** The set `M_(H)` of points whose stabilizer is conjugate to a
  principal stabilizer `H` is open
  (`TauCeti.MulAction.IsPrincipalStabilizer.isOpen_setOf_exists_stabilizer_smul_eq`). If `M / G` is
  preconnected, `M_(H)` is the set of principal points
  (`TauCeti.MulAction.IsPrincipalStabilizer.setOf_exists_stabilizer_smul_eq_eq_principalPoints`),
  so it is dense, and connected if `G` is connected.

**Proof.** Let `P` be the set of principal points. The heart of the proof is local: every open
invariant neighbourhood of a point `x` contains an open invariant neighbourhood `U` of `x` such
that the orbits through `U ∩ P` form a preconnected set. This is proved by well-founded induction
on the orbit type of `x`. Let `K = G_x`. The slice theorem identifies a neighbourhood of the orbit
of `x` with `G ×_K V` for a linear representation `V` of the compact group `K`, the point `[g, v]`
having stabilizer `g K_v g⁻¹`. Take for `U` the image of `G ×_K W` for a small convex `K`-invariant
neighbourhood `W` of `0`.

* If `K` acts trivially on `V`, all points of `U` have the orbit type of `x`, and `U ⊆ P`.
* Otherwise the fixed vectors `V^K` have empty interior. The points of `U` of the orbit type of
  `x` are the classes `[g, v]` with `v ∈ W ∩ V^K`, which are limits of points with smaller
  stabilizers, so none of them is principal (`ProperSMul.mem_principalPoints_iff`). The points of
  `W` not fixed by `K` are the translates of a preconnected set `D`: all of them if `V^K` has
  codimension at least two, as the complement of `V^K` is then connected, and one of the two
  half-spaces of `W` in codimension one, as some element of `K` acts by `-1` on the line
  `V / V^K`. So the orbits through `U ∩ P` lie among the orbits through the image of `D`, which
  have smaller orbit type; they are dense among them since `P` is dense, and near each of them they
  form a preconnected set by the induction hypothesis. A dense subset of a preconnected set whose
  traces near every point are preconnected is preconnected
  (`IsPreconnected.of_subset_closure_of_isPreconnected_inter`).

If `M / G` is preconnected, the same argument, applied to the whole orbit space, shows that the
orbits through `P` form a preconnected set. The orbit type is locally constant on them, so it is
constant on `P`. The stabilizer `H` of a principal point is then principal, as every stabilizer
contains the stabilizer of some principal point
(`ProperSMul.exists_mem_principalPoints_stabilizer_le`). If `G` is connected, `P` is the preimage
of a preconnected set of orbits under the open quotient map, whose fibres are the connected orbits
(`IsOpenMap.isPreconnected_preimage`).

Lerman, Meinrenken, Tolman and Woodward use the principal orbit type, in its infinitesimal form,
in their proof of Kirwan's convexity theorem for a compact connected group: a momentum map has
constant rank on it, and they use that it is open, dense and connected and that its orbit space is
connected.

## Main results

* `ProperSMul.isPreconnected_image_quotientMk_principalPoints`: the principal orbits form a
  preconnected subset of a preconnected orbit space.
* `ProperSMul.exists_stabilizer_smul_eq_of_mem_principalPoints`: on a preconnected orbit space, the
  orbit type is constant on the principal points.
* `ProperSMul.isPreconnected_principalPoints`: for a connected group and a preconnected orbit
  space, the principal points form a preconnected set.
* `TauCeti.MulAction.IsPrincipalStabilizer`: a stabilizer with a conjugate in every stabilizer.
* `ProperSMul.exists_isPrincipalStabilizer`: principal stabilizers exist on a connected orbit
  space.
* `TauCeti.MulAction.IsPrincipalStabilizer.exists_map_conj_eq`: a compact principal stabilizer is
  conjugate to every other one.
* `TauCeti.MulAction.IsPrincipalStabilizer.setOf_exists_stabilizer_smul_eq_eq_principalPoints`:
  on a preconnected orbit space, the principal orbit type is the set of principal points.
* `TauCeti.MulAction.IsPrincipalStabilizer.isConnected_setOf_exists_stabilizer_smul_eq`: for a
  connected group and a preconnected orbit space, the principal orbit type is connected.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter IV,
  Section 3 (the principal orbit type theorem for compact groups).
* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Universitext, Springer, 2000, Section 2.8
  (the principal orbit type theorem for proper actions).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Non-abelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Proposition 2.6 and the proof of Lemma 3.8.
-/

public section

open Function Set Filter Manifold MulAction Module TauCeti.MulAction
open scoped ContDiff Manifold Topology

/-! ### Principal stabilizers -/

namespace TauCeti.MulAction

/-- **Principal stabilizers.** A subgroup `H` of `G` is a principal stabilizer of the action of
`G` on `M` if it is the stabilizer of a point of `M` and a conjugate of it is contained in the
stabilizer of every point: its orbit type `(H)` is the smallest one. For a proper smooth action of
a Lie group with connected orbit space, a principal stabilizer exists, it is unique up to
conjugacy, and the points whose stabilizer is conjugate to it are the principal points
(`ProperSMul.exists_isPrincipalStabilizer`,
`TauCeti.MulAction.IsPrincipalStabilizer.exists_map_conj_eq`,
`TauCeti.MulAction.IsPrincipalStabilizer.setOf_exists_stabilizer_smul_eq_eq_principalPoints`). -/
structure IsPrincipalStabilizer (G M : Type*) [Group G] [MulAction G M] (H : Subgroup G) :
    Prop where
  /-- `H` is the stabilizer of a point. -/
  exists_stabilizer_eq : ∃ x : M, stabilizer G x = H
  /-- A conjugate of `H` is contained in the stabilizer of every point. -/
  exists_le_stabilizer_smul (y : M) : ∃ g : G, H ≤ stabilizer G (g • y)

end TauCeti.MulAction

namespace TauCeti

/-! ### The linear model -/

section Linear

variable {K V : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction K V]
  [ContinuousSMul K V] [SMulCommClass K ℝ V]

/-- A continuous multiplicative function `c` from a compact group to `ℝ` with `c 1 = 1` takes
values of absolute value `1`: the powers of its values are bounded. -/
private theorem abs_eq_one_of_map_mul {c : K → ℝ} (hc : Continuous c) (h1 : c 1 = 1)
    (hmul : ∀ k k' : K, c (k * k') = c k * c k') (k : K) : |c k| = 1 := by
  have hpow (k : K) (n : ℕ) : c (k ^ n) = c k ^ n := by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, hmul, ih, pow_succ]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hle (k : K) : |c k| ≤ 1 := by
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
    have := hC (k ^ n) (mem_univ _)
    rw [hpow, Real.norm_eq_abs, abs_pow] at this
    linarith
  have h1' : |c k| * |c k⁻¹| = 1 := by rw [← abs_mul, ← hmul, mul_inv_cancel, h1, abs_one]
  nlinarith [hle k, hle k⁻¹, abs_nonneg (c k), abs_nonneg (c k⁻¹)]

omit [FiniteDimensional ℝ V] in
/-- If an element `k` of a compact group acting continuously and linearly fixes `k • e - e`, then
it fixes `e`: otherwise the translates `k ^ n • e = e + n • (k • e - e)` would be unbounded. -/
private theorem smul_eq_of_smul_sub_eq {k : K} {e : V} (hd : k • (k • e - e) = k • e - e) :
    k • e = e := by
  have hcont : Continuous fun k : K ↦ k • e := continuous_id.smul continuous_const
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hpow (n : ℕ) : k ^ n • e = e + (n : ℝ) • (k • e - e) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', mul_smul, ih, smul_add, smul_comm, hd, Nat.cast_succ, add_smul, one_smul]
        abel
  by_contra hne
  have hpos : 0 < ‖k • e - e‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + ‖e‖) / ‖k • e - e‖)
  have h₁ := hC (k ^ n) (mem_univ _)
  rw [hpow] at h₁
  have h₂ : ‖(n : ℝ) • (k • e - e)‖ ≤ ‖e + (n : ℝ) • (k • e - e)‖ + ‖e‖ := by
    simpa using norm_sub_le (e + (n : ℝ) • (k • e - e)) e
  rw [norm_smul, Real.norm_natCast] at h₂
  rw [div_lt_iff₀ hpos] at hn
  linarith

/-- **A compact group flips a fixed hyperplane.** If the vectors fixed by a compact group `K`
acting continuously and linearly on `V` are the kernel of a linear form `ℓ` with `ℓ e = 1`, some
element of `K` negates `ℓ`. Indeed `ℓ (k • v) = c k * ℓ v` for a continuous character `c` of `K`,
with values `±1`; if it were trivial, `k • e - e` would be fixed for every `k`, so `e` would be
fixed. -/
private theorem exists_forall_apply_smul_eq_neg (ℓ : V →ₗ[ℝ] ℝ)
    (hℓ : ∀ v, ℓ v = 0 ↔ ∀ k : K, k • v = v) {e : V} (he : ℓ e = 1) :
    ∃ k : K, ∀ v, ℓ (k • v) = -ℓ v := by
  set c : K → ℝ := fun k ↦ ℓ (k • e)
  have hc (k : K) (v : V) : ℓ (k • v) = c k * ℓ v := by
    have hfix : k • (v - ℓ v • e) = v - ℓ v • e := (hℓ _).1 (by simp [he]) k
    calc ℓ (k • v) = ℓ (k • (v - ℓ v • e)) + ℓ (k • (ℓ v • e)) := by
          rw [← map_add, ← smul_add, sub_add_cancel]
      _ = c k * ℓ v := by
          rw [hfix, smul_comm, map_smul, map_sub, map_smul, he, smul_eq_mul, smul_eq_mul]
          ring
  have hcont : Continuous c :=
    (LinearMap.continuous_of_finiteDimensional ℓ).comp (continuous_id.smul continuous_const)
  have habs := abs_eq_one_of_map_mul hcont (by simp [c, he]) fun k k' ↦ by
    simp only [c, mul_smul]
    exact hc k _
  by_cases hneg : ∃ k : K, c k = -1
  · obtain ⟨k, hk⟩ := hneg
    exact ⟨k, fun v ↦ by rw [hc, hk, neg_one_mul]⟩
  push Not at hneg
  have hfix (k : K) : k • e = e := by
    refine smul_eq_of_smul_sub_eq ((hℓ _).1 ?_ k)
    rw [map_sub, hc, ((abs_eq zero_le_one).1 (habs k)).resolve_right (hneg k), he, one_mul,
      sub_self]
  exact absurd ((hℓ e).2 hfix) (by rw [he]; exact one_ne_zero)

/-- **Removing a subspace of codimension at least two from a convex open set.** If `F` is a
subspace of codimension at least two and `W` is a convex open neighbourhood of `0`, then `W \ F`
is preconnected: the radial map `v ↦ (1 + gauge W v)⁻¹ • v` carries the connected complement of
`F` onto it. -/
private theorem isPreconnected_diff_of_one_lt_finrank {F : Submodule ℝ V}
    (hF : 1 < finrank ℝ (V ⧸ F)) {W : Set V} (hWo : IsOpen W) (hWc : Convex ℝ W)
    (hW0 : (0 : V) ∈ W) : IsPreconnected (W \ F) := by
  have hg := continuous_gauge hWc (hWo.mem_nhds hW0)
  have hlt (v : V) : gauge W v < 1 ↔ v ∈ W := by
    rw [gauge_lt_one_iff_mem_interior hWc (hWo.mem_nhds hW0), hWo.interior_eq]
  have hsmul (a : ℝ) (ha : 0 < a) (v : V) : a • v ∈ F ↔ v ∈ F :=
    ⟨fun h ↦ by simpa [ha.ne'] using F.smul_mem a⁻¹ h, F.smul_mem a⟩
  have himage : (fun v ↦ (1 + gauge W v)⁻¹ • v) '' (F : Set V)ᶜ = W \ F := by
    ext w
    simp only [mem_image, mem_compl_iff, SetLike.mem_coe, Set.mem_sdiff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hpos : 0 < 1 + gauge W v := by linarith [gauge_nonneg (s := W) v]
      refine ⟨(hlt _).1 ?_, (hsmul _ (inv_pos.2 hpos) v).not.2 hv⟩
      rw [gauge_smul_of_nonneg (inv_pos.2 hpos).le, smul_eq_mul, inv_mul_lt_iff₀ hpos]
      linarith
    · rintro ⟨hw, hwF⟩
      have hgw := (hlt w).2 hw
      have hpos : 0 < 1 - gauge W w := by linarith
      refine ⟨(1 - gauge W w)⁻¹ • w, (hsmul _ (inv_pos.2 hpos) w).not.2 hwF, ?_⟩
      rw [gauge_smul_of_nonneg (inv_pos.2 hpos).le, smul_eq_mul, smul_smul]
      convert one_smul ℝ w using 2
      field_simp
      ring
  rw [← himage]
  have hφ : Continuous fun v ↦ (1 + gauge W v)⁻¹ • v :=
    ((continuous_const.add hg).inv₀ fun v ↦
      (add_pos_of_pos_of_nonneg one_pos (gauge_nonneg v)).ne').smul continuous_id
  exact (isConnected_compl_of_one_lt_codim (by exact_mod_cast
    (finrank_eq_rank ℝ (V ⧸ F)) ▸ (Nat.one_lt_cast.2 hF))).isPreconnected.image _
    hφ.continuousOn

omit [FiniteDimensional ℝ V] in
/-- Every neighbourhood of `0` contains a convex `K`-invariant open neighbourhood of `0`: the
points all of whose translates lie in a small ball. -/
private theorem exists_isOpen_convex_forall_smul_mem {N : Set V} (hN : N ∈ 𝓝 (0 : V)) :
    ∃ W : Set V, IsOpen W ∧ Convex ℝ W ∧ (0 : V) ∈ W ∧ W ⊆ N ∧
      ∀ k : K, ∀ v ∈ W, k • v ∈ W := by
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  set W : Set V :=
    ((⟨Metric.ball 0 r, Metric.isOpen_ball⟩ : TopologicalSpace.Opens V).invariantCore K : Set V)
  have hW (v : V) : v ∈ W ↔ ∀ k : K, k • v ∈ Metric.ball (0 : V) r :=
    TopologicalSpace.Opens.mem_invariantCore
  refine ⟨W, TopologicalSpace.Opens.isOpen _, fun v hv w hw a b ha hb hab ↦ (hW _).2 fun k ↦ ?_,
    (hW 0).2 fun k ↦ by simpa using hr, fun v hv ↦ hrN (by simpa using (hW v).1 hv 1),
    fun k v hv ↦ TopologicalSpace.Opens.smul_mem_invariantCore hv k⟩
  rw [smul_add, smul_comm k a, smul_comm k b]
  exact convex_ball 0 r ((hW v).1 hv k) ((hW w).1 hw k) ha hb hab

/-- **Small invariant convex neighbourhoods of `0` in a linear model.** Let a compact group `K`
act continuously and linearly on `V`. Every neighbourhood of `0` contains a convex open
neighbourhood `W` of `0` whose points not fixed by `K` are the translates of the points of a
preconnected set `D` of such points, and either `K` fixes `W` pointwise or the non-fixed points are
dense in `W`. If the fixed vectors have codimension at least two, `D` is the set of all non-fixed
points of `W`; in codimension one it is the half of them on which a linear form with kernel the
fixed vectors is positive, and some element of `K` exchanges the halves. -/
private theorem exists_convex_forall_exists_smul_mem {N : Set V} (hN : N ∈ 𝓝 (0 : V)) :
    ∃ W : Set V, IsOpen W ∧ Convex ℝ W ∧ (0 : V) ∈ W ∧ W ⊆ N ∧
      ((∀ v ∈ W, ∀ k : K, k • v = v) ∨ ∀ v ∈ W, v ∈ closure {v | v ∈ W ∧ ∃ k : K, k • v ≠ v}) ∧
      ∃ D ⊆ {v | v ∈ W ∧ ∃ k : K, k • v ≠ v}, IsPreconnected D ∧
        ∀ v ∈ W, (∃ k : K, k • v ≠ v) → ∃ k : K, k • v ∈ D := by
  obtain ⟨W, hWo, hWc, hW0, hWN, hWK⟩ := exists_isOpen_convex_forall_smul_mem (K := K) hN
  -- The fixed vectors form a subspace `F`. Unless it is everything, it has empty interior, and the
  -- non-fixed points are dense.
  set F : Submodule ℝ V := (Representation.ofDistribMulAction ℝ K V).invariants
  have hF (v : V) : v ∈ F ↔ ∀ k : K, k • v = v := by simp [F, Representation.mem_invariants]
  have hnF (v : V) : v ∉ F ↔ ∃ k : K, k • v ≠ v := by simp [hF]
  have hfix : (∀ v ∈ W, ∀ k : K, k • v = v) ∨
      ∀ v ∈ W, v ∈ closure {v | v ∈ W ∧ ∃ k : K, k • v ≠ v} := by
    by_cases hFtop : F = ⊤
    · exact .inl fun v _ ↦ (hF v).1 (hFtop ▸ Submodule.mem_top)
    have hd : Dense (F : Set V)ᶜ := by
      rw [← interior_eq_empty_iff_dense_compl, ← not_nonempty_iff_eq_empty]
      exact fun hne ↦ hFtop (Submodule.eq_top_of_nonempty_interior' F hne)
    refine .inr fun v hv ↦ closure_mono ?_ (hd.open_subset_closure_inter hWo hv)
    exact fun w hw ↦ ⟨hw.1, (hnF w).1 hw.2⟩
  refine ⟨W, hWo, hWc, hW0, hWN, hfix, ?_⟩
  rcases Nat.lt_or_ge 1 (finrank ℝ (V ⧸ F)) with h2 | h1
  · -- Codimension at least two: all non-fixed points of `W`.
    refine ⟨W \ F, fun v hv ↦ ⟨hv.1, (hnF v).1 hv.2⟩, isPreconnected_diff_of_one_lt_finrank h2 hWo
      hWc hW0, fun v hv hvF ↦ ⟨1, by simpa using ⟨hv, (hnF v).2 hvF⟩⟩⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h0 | h1
  · -- Codimension zero: every vector is fixed.
    have hFtop : F = ⊤ := Submodule.Quotient.subsingleton_iff.1 (finrank_zero_iff.1 h0)
    exact ⟨∅, empty_subset _, isPreconnected_empty,
      fun v _ hv ↦ ((hnF v).2 hv (hFtop ▸ Submodule.mem_top)).elim⟩
  -- Codimension one: `F` is the kernel of a linear form `ℓ`, and the non-fixed points of `W` are
  -- the convex half `D` on which `ℓ > 0` and its image under an element negating `ℓ`.
  let ℓ : V →ₗ[ℝ] ℝ :=
    (LinearEquiv.ofFinrankEq (V ⧸ F) ℝ (h1.trans (finrank_self ℝ).symm)).toLinearMap ∘ₗ F.mkQ
  have hℓ (v : V) : ℓ v = 0 ↔ ∀ k : K, k • v = v := by
    simp [ℓ, Submodule.Quotient.mk_eq_zero, hF]
  obtain ⟨e, he⟩ : ∃ e, ℓ e = 1 :=
    ((LinearEquiv.ofFinrankEq (V ⧸ F) ℝ (h1.trans (finrank_self ℝ).symm)).surjective.comp
      F.mkQ_surjective) 1
  obtain ⟨k₀, hk₀⟩ := exists_forall_apply_smul_eq_neg ℓ hℓ he
  refine ⟨{v | v ∈ W ∧ 0 < ℓ v}, fun v hv ↦ ⟨hv.1, not_forall.1 fun h ↦ hv.2.ne' ((hℓ v).2 h)⟩,
    (hWc.inter (convex_halfSpace_gt ℓ.isLinear 0)).isPreconnected, fun v hv ⟨k, hk⟩ ↦ ?_⟩
  rcases (show ℓ v ≠ 0 from fun h ↦ hk ((hℓ v).1 h k)).lt_or_gt with hneg | hpos
  · exact ⟨k₀, hWK k₀ v hv, by rw [hk₀]; linarith⟩
  · exact ⟨1, by simpa using hv, by simpa using hpos⟩

end Linear

/-! ### Orbit types and stabilizers of a slice -/

section Conj

variable {G M : Type*} [Group G] [MulAction G M]

/-- A translate of `y` has a stabilizer strictly contained in `G_(g • x)` exactly when a translate
of `y` has a stabilizer strictly contained in `G_x`. -/
private theorem exists_stabilizer_smul_lt_smul_iff {x y : M} (g : G) :
    (∃ h : G, stabilizer G (h • y) < stabilizer G (g • x)) ↔
      ∃ h : G, stabilizer G (h • y) < stabilizer G x := by
  have hc (h : G) : stabilizer G ((g * h) • y) < stabilizer G (g • x) ↔
      stabilizer G (h • y) < stabilizer G x := by
    rw [mul_smul, stabilizer_smul_eq_stabilizer_map_conj (g := g),
      stabilizer_smul_eq_stabilizer_map_conj (g := g),
      Subgroup.map_lt_map_iff_of_injective (MulAut.conj g).injective]
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨g⁻¹ * h, (hc _).1 (by rwa [mul_inv_cancel_left])⟩,
    fun ⟨h, hh⟩ ↦ ⟨g * h, (hc h).2 hh⟩⟩

/-- If `K` fixes `z`, then the stabilizer `K_z` is all of `K`, as a subgroup of `G`. -/
private theorem map_subtype_stabilizer_eq_of_forall_smul_eq {Z : Type*} {K : Subgroup G}
    [MulAction K Z] {z : Z} (hz : ∀ k : K, k • z = z) : (stabilizer K z).map K.subtype = K :=
  le_antisymm (Subgroup.map_subtype_le _) fun k hk ↦ ⟨⟨k, hk⟩, hz _, rfl⟩

/-- If `K` does not fix `z`, then the stabilizer `K_z` is a proper subgroup of `K`, as a subgroup
of `G`. -/
private theorem map_subtype_stabilizer_lt_of_exists_smul_ne {Z : Type*} {K : Subgroup G}
    [MulAction K Z] {z : Z} (hz : ∃ k : K, k • z ≠ z) : (stabilizer K z).map K.subtype < K := by
  refine (Subgroup.map_subtype_le _).lt_of_ne fun h ↦ ?_
  obtain ⟨k, hk⟩ := hz
  obtain ⟨k', hk', hkk'⟩ : (k : G) ∈ (stabilizer K z).map K.subtype := by
    rw [h]
    exact k.property
  exact hk (Subtype.ext hkk' ▸ hk')

end Conj

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {M : Type*} [TopologicalSpace M] [MulAction G M] [ProperSMul G M]

include I in
/-- **Strict subconjugacy of stabilizers is well-founded.** For a proper smooth action of a
finite-dimensional real Lie group, there is no infinite sequence of points each of which has a
translate whose stabilizer is strictly contained in that of the previous one. -/
private theorem wellFounded_exists_stabilizer_smul_lt :
    WellFounded fun y x : M ↦ ∃ g : G, stabilizer G (g • y) < stabilizer G x := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  refine ⟨fun x ↦ ?_⟩
  suffices h : ∀ K : {K : Subgroup G // IsCompact (K : Set G)}, ∀ x : M,
      stabilizer G x = K.val → Acc (fun y x : M ↦ ∃ g : G, stabilizer G (g • y) < stabilizer G x) x
    from h ⟨_, ProperSMul.isCompact_stabilizer x⟩ x rfl
  intro K
  induction K using (I.wellFoundedLT_isCompact G).induction with
  | _ K ih =>
  intro x hx
  refine Acc.intro x fun y ⟨g, hg⟩ ↦ ?_
  -- The translate `g • y` has a stabilizer smaller than `K`, and the relation only depends on the
  -- orbit of `y`.
  have hacc := ih ⟨_, ProperSMul.isCompact_stabilizer (g • y)⟩
    (show stabilizer G (g • y) < K.val from hg.trans_eq hx) (g • y) rfl
  exact Acc.intro y fun z hz ↦ hacc.inv ((exists_stabilizer_smul_lt_smul_iff g).2 hz)

end Lie

/-! ### The inductive step on a tube -/

section TubeStep

variable {G M : Type*} [Group G] [MulAction G M] {Z : Type*} [TopologicalSpace Z]

/-- The orbits through an invariant set `A` and through a set `B` are the orbits through
`A ∩ B`. -/
private theorem image_quotientMk_inter_of_forall_smul_mem {A : Set M}
    (hA : ∀ g : G, ∀ y ∈ A, g • y ∈ A) (B : Set M) :
    Quotient.mk (orbitRel G M) '' A ∩ Quotient.mk (orbitRel G M) '' B =
      Quotient.mk (orbitRel G M) '' (A ∩ B) := by
  refine Subset.antisymm ?_ (subset_inter (image_mono inter_subset_left)
    (image_mono inter_subset_right))
  rintro _ ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
  obtain ⟨g, rfl⟩ := orbitRel_apply.1 (Quotient.exact hab)
  exact ⟨g • a, ⟨hA g a ha, hb⟩, hab⟩

variable [TopologicalSpace M]

/-- **The tube step when `K` fixes the slice.** If every point `ι z` of a preconnected slice `W`
has stabilizer `G_x`, then every point of the open tube `U = G • ι(W)` has the orbit type of `x`
and is a principal point, and the orbits through the principal points of `U` are the orbits through
the preconnected set `ι(W)`. -/
private theorem isPreconnected_image_quotientMk_inter_of_stabilizer_eq {x : M} {ι : Z → M}
    (hι : Continuous ι) {W : Set Z} (hW : IsPreconnected W)
    (hWx : ∀ z ∈ W, stabilizer G (ι z) = stabilizer G x) {U : Set M} (hU : IsOpen U)
    (hUW : ∀ y, y ∈ U ↔ ∃ g : G, ∃ z ∈ W, y = g • ι z) :
    IsPreconnected (Quotient.mk (orbitRel G M) '' (U ∩ principalPoints G M)) := by
  have htype (y : M) (hy : y ∈ U) : ∃ g : G, stabilizer G (g • y) = stabilizer G x := by
    obtain ⟨g, z, hz, rfl⟩ := (hUW y).1 hy
    exact ⟨g⁻¹, by rw [inv_smul_smul, hWx z hz]⟩
  have hUP : U ⊆ principalPoints G M := fun y hy ↦ mem_principalPoints.2 <| by
    obtain ⟨g, hg⟩ := htype y hy
    filter_upwards [hU.mem_nhds hy] with y' hy'
    obtain ⟨g', hg'⟩ := htype y' hy'
    exact ⟨g⁻¹ * g', stabilizer_mul_smul_eq (stabilizer_inv_smul_eq hg) hg'⟩
  have hπU : Quotient.mk (orbitRel G M) '' U = Quotient.mk (orbitRel G M) '' (ι '' W) := by
    refine Subset.antisymm ?_ (image_mono (image_subset_iff.2 fun z hz ↦
      (hUW _).2 ⟨1, z, hz, (one_smul _ _).symm⟩))
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨g, z, hz, rfl⟩ := (hUW y).1 hy
    exact ⟨ι z, mem_image_of_mem ι hz, (Quotient.sound (orbitRel_apply.2 (mem_orbit _ g))).symm⟩
  rw [inter_eq_left.2 hUP, hπU]
  exact (hW.image ι hι.continuousOn).image _ continuous_quot_mk.continuousOn

variable [ContinuousConstSMul G M]

/-- **The inductive step on a tube.** Let `K = G_x`, and let `U = G • ι(W)` be an open set swept out
by a continuous `K`-equivariant map `ι : Z → M` on a preconnected set `W`, with `G_(ι z) = K_z` on
`W`. Suppose that the principal points are dense and that none of them is a limit of points with
strictly smaller stabilizers. Suppose that the points of `W` not fixed by `K` are the translates of
a preconnected set `D` of such points, and that either `K` fixes `W` pointwise or the non-fixed
points are dense in `W`. If every point of smaller orbit type than `x` has arbitrarily small open
invariant neighbourhoods whose principal points form a preconnected set of orbits, then the
principal points of `U` form a preconnected set of orbits.

If `K` fixes `W`, all points of `U` have the orbit type of `x` and are principal. Otherwise no
principal point of `U` has the orbit type of `x`, so its orbit is among the orbits through the
preconnected set `ι(D)` of points of smaller orbit type; the principal orbits are dense among these,
and preconnected near each of them by the hypothesis on smaller orbit types. -/
private theorem isPreconnected_image_quotientMk_inter_of_tube {x : M}
    [MulAction (stabilizer G x) Z] (hPd : Dense (principalPoints G M))
    (hmin : ∀ y ∈ principalPoints G M, ∀ᶠ z in 𝓝 y, ¬stabilizer G z < stabilizer G y)
    (ih : ∀ y : M, (∃ g : G, stabilizer G (g • y) < stabilizer G x) → ∀ N : Set M, IsOpen N →
      (∀ g : G, ∀ y ∈ N, g • y ∈ N) → y ∈ N → ∃ U : Set M, IsOpen U ∧
        (∀ g : G, ∀ y ∈ U, g • y ∈ U) ∧ y ∈ U ∧ U ⊆ N ∧
        IsPreconnected (Quotient.mk (orbitRel G M) '' (U ∩ principalPoints G M)))
    (ι : Z →ₑ[((↑) : stabilizer G x → G)] M) (hι : Continuous ι) {W : Set Z}
    (hW : IsPreconnected W)
    (hstab : ∀ z ∈ W,
      stabilizer G (ι z) = (stabilizer (stabilizer G x) z).map (stabilizer G x).subtype)
    (hfix : (∀ z ∈ W, ∀ k : stabilizer G x, k • z = z) ∨
      ∀ z ∈ W, z ∈ closure {z | z ∈ W ∧ ∃ k : stabilizer G x, k • z ≠ z})
    {D : Set Z} (hDW : D ⊆ {z | z ∈ W ∧ ∃ k : stabilizer G x, k • z ≠ z})
    (hD : IsPreconnected D)
    (hDcov : ∀ z ∈ W, (∃ k : stabilizer G x, k • z ≠ z) → ∃ k : stabilizer G x, k • z ∈ D)
    {U : Set M} (hU : IsOpen U) (hUW : ∀ y, y ∈ U ↔ ∃ g : G, ∃ z ∈ W, y = g • ι z) :
    IsPreconnected (Quotient.mk (orbitRel G M) '' (U ∩ principalPoints G M)) := by
  set π := Quotient.mk (orbitRel G M)
  have hπ : IsOpenQuotientMap π := isOpenQuotientMap_quotientMk
  have hπs (g : G) (y : M) : π (g • y) = π y := Quotient.sound (orbitRel_apply.2 (mem_orbit y g))
  have hιU {z : Z} (hz : z ∈ W) : ι z ∈ U := (hUW _).2 ⟨1, z, hz, (one_smul _ _).symm⟩
  have hUG (g : G) (y : M) (hy : y ∈ U) : g • y ∈ U := by
    obtain ⟨g', z, hz, rfl⟩ := (hUW y).1 hy
    exact (hUW _).2 ⟨g * g', z, hz, (mul_smul _ _ _).symm⟩
  -- The points `ι z` with `z` fixed by `K` have stabilizer `K`, the others a smaller one.
  have heq {z : Z} (hz : z ∈ W) (hzf : ∀ k : stabilizer G x, k • z = z) :
      stabilizer G (ι z) = stabilizer G x := by
    rw [hstab z hz, map_subtype_stabilizer_eq_of_forall_smul_eq hzf]
  have hlt {z : Z} (hz : z ∈ W) (hzf : ∃ k : stabilizer G x, k • z ≠ z) :
      stabilizer G (ι z) < stabilizer G x :=
    hstab z hz ▸ map_subtype_stabilizer_lt_of_exists_smul_ne hzf
  rcases hfix with hfix | hfix
  · exact isPreconnected_image_quotientMk_inter_of_stabilizer_eq hι hW
      (fun z hz ↦ heq hz (hfix z hz)) hU hUW
  refine ((hD.image ι hι.continuousOn).image π hπ.continuous.continuousOn
    ).of_subset_closure_of_isPreconnected_inter ?_ ?_ ?_
  · -- Every orbit through a principal point of `U` meets `ι(D)`: the point is a translate of a
    -- point `ι z`, and if `z` were fixed by `K`, the principal point `ι z` of stabilizer `K` would
    -- be a limit of points `ι z'` with smaller stabilizers.
    rintro _ ⟨y, ⟨hyU, hyP⟩, rfl⟩
    obtain ⟨g, z, hz, rfl⟩ := (hUW y).1 hyU
    by_cases hzf : ∃ k : stabilizer G x, k • z ≠ z
    · obtain ⟨k, hk⟩ := hDcov z hz hzf
      exact ⟨ι (k • z), mem_image_of_mem ι hk, by rw [map_smulₛₗ, hπs, hπs]⟩
    push Not at hzf
    have hfr : ∃ᶠ y in 𝓝 (ι z), stabilizer G y < stabilizer G (ι z) :=
      (hι.tendsto z).frequently ((mem_closure_iff_frequently.1 (hfix z hz)).mono fun z' hz' ↦
        (hlt hz'.1 hz'.2).trans_eq (heq hz hzf).symm)
    obtain ⟨_, hnlt, hlt'⟩ :=
      ((hmin _ ((smul_mem_principalPoints_iff g).1 hyP)).and_frequently hfr).exists
    exact (hnlt hlt').elim
  · -- The orbits through `ι(D) ⊆ U` are limits of principal orbits through `U`, as the principal
    -- points are dense.
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact image_closure_subset_closure_image hπ.continuous
      (mem_image_of_mem π (hPd.open_subset_closure_inter hU (hιU (hDW hz).1)))
  · -- Near an orbit through `ι(D)`, of smaller orbit type, use the hypothesis.
    rintro _ ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, -⟩
    obtain ⟨U', hU', hU'G, hzU', hU'U, hpre⟩ :=
      ih (ι z) ⟨1, by rw [one_smul]; exact hlt (hDW hz).1 (hDW hz).2⟩ U hU hUG (hιU (hDW hz).1)
    refine ⟨π '' U', hπ.isOpenMap.image_mem_nhds (hU'.mem_nhds hzU'), ?_⟩
    rwa [image_quotientMk_inter_of_forall_smul_mem hU'G, ← inter_assoc, inter_eq_left.2 hU'U]

end TubeStep

/-! ### The principal orbits form a preconnected set -/

section Proper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ E HG} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {HM : Type*} [TopologicalSpace HM] {I' : ModelWithCorners ℝ E' HM} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]

variable (I I')

include I I' in
/-- **Principal points near a point form a preconnected set of orbits.** For a proper smooth
action of a finite-dimensional real Lie group on a manifold without boundary, every open invariant
neighbourhood `N` of a point `x` contains an open invariant neighbourhood `U` of `x` such that the
orbits through the principal points of `U` form a preconnected set.

The proof is by well-founded induction on the orbit type of `x`, on a tube `G • ι(W)` around the
orbit of `x` given by the slice theorem, with `W` a small convex neighbourhood of `0` in the linear
slice. -/
private theorem exists_isOpen_isPreconnected_image_quotientMk_inter (x : M) :
    ∀ N : Set M, IsOpen N → (∀ g : G, ∀ y ∈ N, g • y ∈ N) → x ∈ N →
      ∃ U : Set M, IsOpen U ∧ (∀ g : G, ∀ y ∈ U, g • y ∈ U) ∧ x ∈ U ∧ U ⊆ N ∧
        IsPreconnected (Quotient.mk (orbitRel G M) '' (U ∩ principalPoints G M)) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  induction x using (wellFounded_exists_stabilizer_smul_lt I (G := G) (M := M)).induction with
  | _ x ih =>
  intro N hN hNG hxN
  -- The tube around the orbit of `x`, for the Lie group structure of `K = G_x`.
  have hK : IsCompact (stabilizer G x : Set G) := ProperSMul.isCompact_stabilizer x
  have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.1 hK
  have : IsClosed (stabilizer G x : Set G) := hK.isClosed
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) (K := stabilizer G x) this
  let _ := d.chartedSpace
  have := d.lieGroup
  have : ContMDiffSMul 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule)
      I ∞ (stabilizer G x) G :=
    d.contMDiffSMul
  obtain ⟨V, _, _, -, -, ι, W, Φ, hι, hι0, -, hW, h0W, -, hΦ, hsource, -⟩ :=
    ProperSMul.exists_partialDiffeomorph_liftRightTranslation I I' (G := G) x
      (F := (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule)
  let _ := BalancedProduct.rightTranslationChartedSpace (stabilizer G x) V I 𝓘(ℝ, V)
    (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule
  have : ContinuousSMul (stabilizer G x) V := ContMDiffSMul.continuousSMul
    (I := 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule))
    (I' := 𝓘(ℝ, V)) ∞
  have : SMulCommClass (stabilizer G x) ℝ V := ContinuousConstSMul.smulCommClass_real _ _
  set e := Φ.toOpenPartialHomeomorph
  have he : ⇑e = BalancedProduct.liftRightTranslation ι := hΦ
  have hes : e.source = {y | ∃ g, ∃ v ∈ W,
      y = BalancedProduct.mk (stabilizer G x) ((stabilizer G x).toRightTranslation g) v} :=
    hsource
  have hinj : InjOn (BalancedProduct.liftRightTranslation ι) {y | ∃ g, ∃ v ∈ W,
      y = BalancedProduct.mk (stabilizer G x) ((stabilizer G x).toRightTranslation g) v} :=
    by simpa only [hes, he] using e.injOn
  -- A small convex slice `W₁ ⊆ ι⁻¹(N)`, sweeping out the open invariant set `U = G • ι(W₁) ⊆ N`.
  obtain ⟨W₁, hW₁, hW₁c, h0W₁, hW₁N, hfix, D, hDW, hD, hDcov⟩ :=
    exists_convex_forall_exists_smul_mem (K := stabilizer G x)
      (inter_mem (hW.mem_nhds h0W)
        (hι.continuous.continuousAt.preimage_mem_nhds (hN.mem_nhds (by rwa [hι0]))))
  have hU := isOpen_setOf_exists_eq_smul_of_tube ι e he hes hW₁ fun v hv ↦ (hW₁N hv).1
  refine ⟨_, hU, fun g y ⟨g', v, hv, hy⟩ ↦ ⟨g * g', v, hv, by rw [hy, mul_smul]⟩,
    ⟨1, 0, h0W₁, by rw [one_smul, hι0]⟩,
    fun y ⟨g, v, hv, hy⟩ ↦ by rw [hy]; exact hNG g _ (hW₁N hv).2,
    isPreconnected_image_quotientMk_inter_of_tube (ProperSMul.dense_principalPoints I I')
      (fun y hy ↦ (ProperSMul.mem_principalPoints_iff I I').1 hy) ih ι hι.continuous
      hW₁c.isPreconnected
      (fun v hv ↦ BalancedProduct.stabilizer_eq_map_subtype_stabilizer ι hinj (hW₁N hv).1)
      hfix hDW hD hDcov hU fun y ↦ Iff.rfl⟩

include I I' in
/-- **The principal orbits form a preconnected set.** For a proper smooth action of a
finite-dimensional real Lie group on a manifold without boundary with preconnected orbit space,
the orbits through the principal points form a preconnected set: they are dense in the orbit
space, and near every orbit they form a preconnected set. -/
theorem _root_.ProperSMul.isPreconnected_image_quotientMk_principalPoints
    [PreconnectedSpace (orbitRel.Quotient G M)] :
    IsPreconnected (Quotient.mk (orbitRel G M) '' principalPoints G M) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have hπ : IsOpenQuotientMap (Quotient.mk (orbitRel G M)) := isOpenQuotientMap_quotientMk
  refine isPreconnected_univ.of_subset_closure_of_isPreconnected_inter (subset_univ _)
    (fun q _ ↦ hπ.surjective.denseRange.dense_image hπ.continuous
      (ProperSMul.dense_principalPoints I I' (G := G)) q) fun q _ ↦ ?_
  obtain ⟨y, rfl⟩ := hπ.surjective q
  obtain ⟨U, hU, hUG, hyU, -, hpre⟩ := exists_isOpen_isPreconnected_image_quotientMk_inter I I'
    (G := G) y univ isOpen_univ (fun _ _ _ ↦ mem_univ _) (mem_univ y)
  exact ⟨_, hπ.isOpenMap.image_mem_nhds (hU.mem_nhds hyU), by
    rwa [image_quotientMk_inter_of_forall_smul_mem hUG]⟩

include I I' in
/-- **The orbit type is constant on the principal points.** For a proper smooth action of a
finite-dimensional real Lie group on a manifold without boundary with preconnected orbit space,
any two principal points have conjugate stabilizers: having conjugate stabilizers is an
equivalence relation between orbits, which holds near every principal orbit, and the principal
orbits form a preconnected set. -/
theorem _root_.ProperSMul.exists_stabilizer_smul_eq_of_mem_principalPoints
    [PreconnectedSpace (orbitRel.Quotient G M)] {x y : M} (hx : x ∈ principalPoints G M)
    (hy : y ∈ principalPoints G M) : ∃ g : G, stabilizer G (g • y) = stabilizer G x := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have hπ : IsOpenQuotientMap (Quotient.mk (orbitRel G M)) := isOpenQuotientMap_quotientMk
  -- Having conjugate stabilizers only depends on the orbits.
  have hT {x y : M} (h : ∃ g : G, stabilizer G (g • y) = stabilizer G x) (x' y' : M)
      (hx' : Quotient.mk (orbitRel G M) x' = Quotient.mk (orbitRel G M) x)
      (hy' : Quotient.mk (orbitRel G M) y' = Quotient.mk (orbitRel G M) y) :
      ∃ g : G, stabilizer G (g • y') = stabilizer G x' := by
    obtain ⟨a, rfl⟩ := orbitRel_apply.1 (Quotient.exact hx')
    obtain ⟨b, rfl⟩ := orbitRel_apply.1 (Quotient.exact hy')
    obtain ⟨g, hg⟩ := h
    exact ⟨a * g * b⁻¹,
      stabilizer_mul_smul_eq (stabilizer_mul_smul_eq rfl hg) (by rw [inv_smul_smul])⟩
  refine (ProperSMul.isPreconnected_image_quotientMk_principalPoints I I').induction₂
    (fun q q' ↦ ∀ x' y' : M, Quotient.mk (orbitRel G M) x' = q →
      Quotient.mk (orbitRel G M) y' = q' → ∃ g : G, stabilizer G (g • y') = stabilizer G x')
    ?_ ?_ ?_ (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) x y rfl rfl
  · rintro _ ⟨z, hz, rfl⟩
    filter_upwards [nhdsWithin_le_nhds (hπ.isOpenMap.image_mem_nhds (mem_principalPoints.1 hz))]
      with _ ⟨w, hw, hwq⟩
    exact hwq ▸ hT hw
  · rintro _ _ _ - ⟨w, -, rfl⟩ - h₁ h₂ x' y' hx' hy'
    obtain ⟨g, hg⟩ := h₁ x' w hx' rfl
    obtain ⟨h, hh⟩ := h₂ w y' rfl hy'
    exact ⟨g * h, stabilizer_mul_smul_eq hg hh⟩
  · rintro _ _ - - h x' y' hx' hy'
    obtain ⟨g, hg⟩ := h y' x' hy' hx'
    exact ⟨g⁻¹, stabilizer_inv_smul_eq hg⟩

include I I' in
/-- **The principal points of a connected group form a preconnected set.** For a proper smooth
action of a connected finite-dimensional real Lie group on a manifold without boundary with
preconnected orbit space, the principal points form a preconnected set: they are the preimage of
the preconnected set of principal orbits under the open quotient map, whose fibres are the
connected orbits. -/
theorem _root_.ProperSMul.isPreconnected_principalPoints
    [PreconnectedSpace (orbitRel.Quotient G M)] [PreconnectedSpace G] :
    IsPreconnected (principalPoints G M) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have hπ : IsOpenQuotientMap (Quotient.mk (orbitRel G M)) := isOpenQuotientMap_quotientMk
  -- The principal points are invariant, so they are the preimage of their set of orbits.
  have hpre : Quotient.mk (orbitRel G M) ⁻¹' (Quotient.mk (orbitRel G M) '' principalPoints G M) =
      principalPoints G M := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro z ⟨y, hy, hyz⟩
    obtain ⟨g, rfl⟩ := orbitRel_apply.1 (Quotient.exact hyz)
    exact (smul_mem_principalPoints_iff g).1 hy
  rw [← hpre]
  refine hπ.isOpenMap.isPreconnected_preimage (fun q _ ↦ ?_)
    (ProperSMul.isPreconnected_image_quotientMk_principalPoints I I') fun q _ ↦ hπ.surjective q
  obtain ⟨y, rfl⟩ := hπ.surjective q
  have hfib : Quotient.mk (orbitRel G M) ⁻¹' {Quotient.mk (orbitRel G M) y} = orbit G y := by
    ext z
    exact Quotient.eq.trans orbitRel_apply
  rw [hfib]
  exact isPreconnected_range (continuous_id.smul continuous_const : Continuous fun g : G ↦ g • y)

include I I' in
/-- **Principal stabilizers exist.** For a proper smooth action of a finite-dimensional real Lie
group on a manifold without boundary with connected orbit space, the stabilizer of a principal
point is a principal stabilizer: every stabilizer contains the stabilizer of a principal point,
which is conjugate to it. -/
theorem _root_.ProperSMul.exists_isPrincipalStabilizer [ConnectedSpace (orbitRel.Quotient G M)] :
    ∃ H : Subgroup G, IsPrincipalStabilizer G M H := by
  have : Nonempty M := (nonempty_quotient_iff (orbitRel G M)).1 inferInstance
  obtain ⟨x₀, hx₀⟩ := (ProperSMul.dense_principalPoints I I' (G := G) (M := M)).nonempty
  refine ⟨stabilizer G x₀, ⟨x₀, rfl⟩, fun y ↦ ?_⟩
  obtain ⟨z, -, hz, hzy⟩ :=
    ProperSMul.exists_mem_principalPoints_stabilizer_le I I' (G := G) y univ_mem
  obtain ⟨g, hg⟩ := ProperSMul.exists_stabilizer_smul_eq_of_mem_principalPoints I I' hx₀ hz
  refine ⟨g, ?_⟩
  rw [← hg, stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj]
  exact Subgroup.map_mono hzy

end Proper

end TauCeti

/-! ### The principal orbit type -/

namespace TauCeti.MulAction.IsPrincipalStabilizer

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {M : Type*} [MulAction G M]

include I in
/-- **Principal stabilizers are unique up to conjugacy.** Two principal stabilizers of an action of
a finite-dimensional real Lie group are conjugate if one of them is compact, as for a proper
action: each is contained in a conjugate of the other, and a compact subgroup contained in a
conjugate of itself equals it. -/
theorem exists_map_conj_eq {H H' : Subgroup G} (hH : IsPrincipalStabilizer G M H)
    (hH' : IsPrincipalStabilizer G M H') (hc : IsCompact (H : Set G)) :
    ∃ g : G, H.map (MulAut.conj g).toMonoidHom = H' := by
  obtain ⟨x, rfl⟩ := hH.exists_stabilizer_eq
  obtain ⟨x', rfl⟩ := hH'.exists_stabilizer_eq
  obtain ⟨a, ha⟩ := hH'.exists_le_stabilizer_smul x
  obtain ⟨b, hb⟩ := hH.exists_le_stabilizer_smul x'
  -- `G_x ≤ G_(b • x') ≤ (b a) G_x (b a)⁻¹`, so all three are equal.
  have hle : stabilizer G (b • x') ≤ (stabilizer G x).map (MulAut.conj (b * a)).toMonoidHom := by
    rw [← stabilizer_smul_eq_stabilizer_map_conj, mul_smul,
      stabilizer_smul_eq_stabilizer_map_conj b x', stabilizer_smul_eq_stabilizer_map_conj b (a • x)]
    exact Subgroup.map_mono ha
  have hconj := Lie.map_conj_eq_of_le_map_conj (I := I) hc _ (hb.trans hle)
  refine ⟨b⁻¹, ?_⟩
  rw [← le_antisymm (hle.trans hconj.le) hb, ← stabilizer_smul_eq_stabilizer_map_conj,
    inv_smul_smul]

end Lie

section Proper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ E HG} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {HM : Type*} [TopologicalSpace HM] {I' : ModelWithCorners ℝ E' HM} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]

variable (I I')

include I I' in
/-- **The principal orbit type is open.** For a proper smooth action of a finite-dimensional real
Lie group on a manifold without boundary, the points whose stabilizer is conjugate to a principal
stabilizer `H` form an open set. Near such a point `x`, the stabilizer of every point is
subconjugate to `G_x` and contains a conjugate of `H`, so it is conjugate to `H`. -/
theorem isOpen_setOf_exists_stabilizer_smul_eq {H : Subgroup G}
    (hH : IsPrincipalStabilizer G M H) :
    IsOpen {x : M | ∃ g : G, stabilizer G (g • x) = H} := by
  obtain ⟨x₁, hx₁⟩ := hH.exists_stabilizer_eq
  have hHc : IsCompact (H : Set G) := hx₁ ▸ ProperSMul.isCompact_stabilizer x₁
  refine isOpen_iff_mem_nhds.2 fun x ⟨g, hg⟩ ↦ ?_
  filter_upwards [ProperSMul.eventually_exists_stabilizer_smul_le I I' (G := G) x]
    with y ⟨a, ha⟩
  obtain ⟨b, hb⟩ := hH.exists_le_stabilizer_smul y
  -- `H ≤ G_(b • y) ≤ c H c⁻¹` for `c = b a⁻¹ g⁻¹`, so all three are equal.
  have hy : b • y = (b * a⁻¹) • a • y := by rw [smul_smul, inv_mul_cancel_right]
  have hle : stabilizer G (b • y) ≤ H.map (MulAut.conj (b * a⁻¹ * g⁻¹)).toMonoidHom := by
    rw [← hg, ← stabilizer_smul_eq_stabilizer_map_conj, smul_smul, inv_mul_cancel_right, hy,
      stabilizer_smul_eq_stabilizer_map_conj (b * a⁻¹) (a • y),
      stabilizer_smul_eq_stabilizer_map_conj (b * a⁻¹) x]
    exact Subgroup.map_mono ha
  have hconj := Lie.map_conj_eq_of_le_map_conj (I := I) hHc _ (hb.trans hle)
  exact ⟨b, le_antisymm (hle.trans hconj.le) hb⟩

include I I' in
/-- **The principal orbit type is the set of principal points.** For a proper smooth action of a
finite-dimensional real Lie group on a manifold without boundary with preconnected orbit space, the
points whose stabilizer is conjugate to a principal stabilizer are the principal points. -/
theorem setOf_exists_stabilizer_smul_eq_eq_principalPoints
    [PreconnectedSpace (orbitRel.Quotient G M)] {H : Subgroup G}
    (hH : IsPrincipalStabilizer G M H) :
    {x : M | ∃ g : G, stabilizer G (g • x) = H} = principalPoints G M := by
  have hsub : {x : M | ∃ g : G, stabilizer G (g • x) = H} ⊆ principalPoints G M :=
    fun x ⟨g, hg⟩ ↦ mem_principalPoints.2 <| by
      filter_upwards [(hH.isOpen_setOf_exists_stabilizer_smul_eq I I').mem_nhds ⟨g, hg⟩]
        with y ⟨a, ha⟩
      exact ⟨g⁻¹ * a, by rw [mul_smul]; exact stabilizer_inv_smul_eq (hg.trans ha.symm)⟩
  refine hsub.antisymm fun x hx ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hH.exists_stabilizer_eq
  obtain ⟨g, hg⟩ := ProperSMul.exists_stabilizer_smul_eq_of_mem_principalPoints I I'
    (hsub ⟨1, by rw [one_smul, hx₀]⟩) hx
  exact ⟨g, hg.trans hx₀⟩

include I I' in
/-- **The principal orbit type is dense.** For a proper smooth action of a finite-dimensional real
Lie group on a manifold without boundary with preconnected orbit space, the points whose stabilizer
is conjugate to a principal stabilizer form a dense set. -/
theorem dense_setOf_exists_stabilizer_smul_eq [PreconnectedSpace (orbitRel.Quotient G M)]
    {H : Subgroup G} (hH : IsPrincipalStabilizer G M H) :
    Dense {x : M | ∃ g : G, stabilizer G (g • x) = H} := by
  rw [hH.setOf_exists_stabilizer_smul_eq_eq_principalPoints I I']
  exact ProperSMul.dense_principalPoints I I'

include I I' in
/-- **The principal orbit type of a connected group is connected.** For a proper smooth action of
a connected finite-dimensional real Lie group on a manifold without boundary with preconnected
orbit space, the points whose stabilizer is conjugate to a principal stabilizer form a connected
set. -/
theorem isConnected_setOf_exists_stabilizer_smul_eq [PreconnectedSpace (orbitRel.Quotient G M)]
    [PreconnectedSpace G] {H : Subgroup G} (hH : IsPrincipalStabilizer G M H) :
    IsConnected {x : M | ∃ g : G, stabilizer G (g • x) = H} := by
  obtain ⟨x₀, hx₀⟩ := hH.exists_stabilizer_eq
  refine ⟨⟨x₀, 1, by rw [one_smul, hx₀]⟩, ?_⟩
  rw [hH.setOf_exists_stabilizer_smul_eq_eq_principalPoints I I']
  exact ProperSMul.isPreconnected_principalPoints I I'

end Proper

end TauCeti.MulAction.IsPrincipalStabilizer
