/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.KempfNess.ClosedOrbit
import TauCeti.Analysis.InnerProductSpace.Adjoint.Unitary
import TauCeti.Analysis.InnerProductSpace.KempfNess.Torus
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The Kempf–Ness theorem for real reductive linear groups: orbit closures

Let `G` be a real reductive linear group on a finite-dimensional real inner product space `V`, and
`𝔭` its symmetric part. This file proves that the closure of every orbit of `G` contains exactly one
closed orbit (`Subgroup.IsRealReductiveLinearGroup.existsUnique_isClosed_orbit_subset_closure`),
which contains the vectors of least norm of the closure
(`Subgroup.IsRealReductiveLinearGroup.mem_orbit_of_forall_norm_le`), and that this orbit is reached
along a one-parameter subgroup: if `G v` is not closed, then for some `A ∈ 𝔭` the vectors
`exp (t A) v` converge, as `t → ∞`, to a vector whose orbit is closed
(`Subgroup.IsRealReductiveLinearGroup.exists_tendsto_isClosed_orbit`).

Let `K` be the group of isometries in `G` and `𝔱` a maximal abelian subspace of `𝔭`, so that
`G = K exp(𝔱) K`. The map `r` that sends a vector to the minimal vector for `exp 𝔱` in the closure
of its orbit under `exp 𝔱` is continuous and invariant under `exp 𝔱`, and it maps closed invariant
sets into themselves (`Submodule.toMinimalVector`). Let `Y` be a closed `G`-invariant set that meets
the closure of `G v`. If `k n (exp (A n) (c n v))` converges to a point of `Y`, where `k n` and
`c n` lie in `K` and `A n` in `𝔱`, and `c` is a limit point of the sequence `c n`, then
`r (c v) ∈ Y`. So `Y` meets the closure of the orbit of `c v` under `exp 𝔱`, and the theorem for
`exp 𝔱` gives the one-parameter subgroup. For uniqueness, let `Y` be a closed orbit in the closure
of `G v` and let `w` be a minimal vector in this closure, the limit of `u n ∈ G v`. By the first
part `r (c n (u n)) ∈ Y` for some `c n ∈ K`, and in the limit `r (c w) = c w` lies in `Y`.

## Main results

* `Subgroup.IsRealReductiveLinearGroup.exists_tendsto_mem_of_closure_orbit_inter_nonempty`: a closed
  `G`-invariant set that meets the closure of the orbit of `v` contains the limit of `exp (t A) v`
  for some `A ∈ 𝔭`.
* `Subgroup.IsRealReductiveLinearGroup.exists_tendsto_isClosed_orbit`: if the orbit of `v` is not
  closed, then for some `A ∈ 𝔭` the vectors `exp (t A) v` converge to a vector outside the orbit of
  `v` whose orbit is closed.
* `Subgroup.IsRealReductiveLinearGroup.existsUnique_isClosed_orbit_subset_closure`: the closure of
  every orbit contains exactly one closed orbit.
* `Subgroup.IsRealReductiveLinearGroup.mem_orbit_of_forall_norm_le`: this closed orbit contains the
  vectors of least norm in the closure.
* `Subgroup.IsRealReductiveLinearGroup.closure_orbit_inter_minimalVectors`: the minimal vectors in
  the closure of an orbit form one orbit of `K`.

## References

* C. Böhm and R. A. Lafuente, *Real geometric invariant theory*, in *Differential geometry in
  the large*, London Math. Soc. Lecture Note Ser. 463, Cambridge University Press (2021),
  Theorem 1.1 and §6.
-/

public section

open NormedSpace Set Filter Topology
open scoped InnerProductSpace

attribute [local instance] TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] {G : Subgroup (V →L[ℝ] V)ˣ} {𝔱 : Submodule ℝ (V →L[ℝ] V)} {v w : V} {Y : Set V}

/-- The elements of a maximal abelian subspace of the symmetric part of `G` are self-adjoint. -/
private theorem isSelfAdjoint (h𝔱 : 𝔱.IsMaximalAbelianIn G.symmetricPartSubmodule) :
    ∀ A ∈ 𝔱, IsSelfAdjoint A :=
  fun _ hA ↦ (mem_symmetricPart.1 (mem_symmetricPartSubmodule.1 (h𝔱.le hA))).1

/-- The elements of a maximal abelian subspace of the symmetric part of `G` commute. -/
private theorem pairwise_commute (h𝔱 : 𝔱.IsMaximalAbelianIn G.symmetricPartSubmodule) :
    (𝔱 : Set (V →L[ℝ] V)).Pairwise Commute :=
  fun _ hA _ hB _ ↦ commute_iff_lie_eq.2 (h𝔱.lie_eq_zero hA hB)

/-- For a maximal abelian subspace `𝔱` of the symmetric part of `G`, the minimal vectors for `G` are
minimal for `exp 𝔱`. -/
private theorem toMinimalVector_eq_self (h𝔱 : 𝔱.IsMaximalAbelianIn G.symmetricPartSubmodule)
    (hv : v ∈ G.minimalVectors) :
    𝔱.toMinimalVector (isSelfAdjoint h𝔱) (pairwise_commute h𝔱) v = v :=
  (Submodule.toMinimalVector_eq_self_iff (isSelfAdjoint h𝔱)).2 <|
    (Submodule.mem_minimalVectors_expSubgroup_iff (isSelfAdjoint h𝔱)).2 fun A hA ↦
      mem_minimalVectors.1 hv A (mem_symmetricPartSubmodule.1 (h𝔱.le hA))

omit [FiniteDimensional ℝ V] [CompleteSpace V] in
/-- The elements of `G`, as operators, map a `G`-invariant set into itself. -/
private theorem apply_mem_of_mapsTo (hYG : ∀ g : G, MapsTo (g • ·) Y Y) {g : (V →L[ℝ] V)ˣ}
    (hg : g ∈ G) (hv : v ∈ Y) : (g : V →L[ℝ] V) v ∈ Y := by
  simpa only [smul_eq_apply] using hYG ⟨g, hg⟩ hv

/-- The retraction onto the minimal vectors of `exp 𝔱` preserves closed `G`-invariant sets. -/
private theorem toMinimalVector_mem (h𝔱 : 𝔱.IsMaximalAbelianIn G.symmetricPartSubmodule)
    (hY : IsClosed Y)
    (hYG : ∀ g : G, MapsTo (g • ·) Y Y) (hv : v ∈ Y) :
    𝔱.toMinimalVector (isSelfAdjoint h𝔱) (pairwise_commute h𝔱) v ∈ Y := by
  refine Submodule.mapsTo_toMinimalVector (isSelfAdjoint h𝔱) hY (fun A hA u hu ↦ ?_) hv
  rw [← TauCeti.expUnit_coe]
  exact apply_mem_of_mapsTo hYG
    (expUnit_mem_of_mem_symmetricPart (mem_symmetricPartSubmodule.1 (h𝔱.le hA))) hu

/-- A closed `G`-invariant set `Y` that meets the closure of the orbit of `v` contains the minimal
vector for `exp 𝔱` in the closure of the orbit of `c v` under `exp 𝔱`, for some `c ∈ K`. -/
private theorem exists_toMinimalVector_mem (hG : G.IsRealReductiveLinearGroup)
    (h𝔱 : 𝔱.IsMaximalAbelianIn G.symmetricPartSubmodule) (hY : IsClosed Y)
    (hYG : ∀ g : G, MapsTo (g • ·) Y Y)
    (hv : (_root_.closure (MulAction.orbit G v) ∩ Y).Nonempty) :
    ∃ c ∈ G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ,
      𝔱.toMinimalVector (isSelfAdjoint h𝔱) (pairwise_commute h𝔱) ((c : V →L[ℝ] V) v) ∈ Y := by
  set r := 𝔱.toMinimalVector (isSelfAdjoint h𝔱) (pairwise_commute h𝔱)
  have hr : Continuous r := Submodule.continuous_toMinimalVector (isSelfAdjoint h𝔱)
  obtain ⟨y, hyv, hy⟩ := hv
  obtain ⟨u, hu, huy⟩ := mem_closure_iff_seq_limit.1 hyv
  choose g hgu using hu
  choose k hk A hA c hc hkc using fun n ↦ hG.exists_mul_expUnit_mul_eq h𝔱 (g n).property
  have hK := ContinuousLinearMap.isCompact_inf_unitarySubgroup_of_isClosed hG.isClosed
  obtain ⟨⟨k₀, c₀⟩, ⟨hk₀, hc₀⟩, φ, hφ, hlim⟩ := (hK.prod hK).tendsto_subseq
    (x := fun n ↦ (k n, c n)) fun n ↦ ⟨hk n, hc n⟩
  have hlimk : Tendsto (fun n ↦ k (φ n)) atTop (𝓝 k₀) := (continuous_fst.tendsto _).comp hlim
  have hlimc : Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) := (continuous_snd.tendsto _).comp hlim
  refine ⟨c₀, hc₀, ?_⟩
  -- `exp (A n) (c n v) = (k n)⁻¹ (u n)` converges to a point of `Y`.
  have h1 : Tendsto (fun n ↦ exp (A (φ n)) ((c (φ n) : V →L[ℝ] V) v)) atTop
      (𝓝 (((k₀⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) y)) := by
    have h (n : ℕ) : (((k n)⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) (u n) =
        exp (A n) ((c n : V →L[ℝ] V) v) := by
      simp only [← hgu, smul_eq_apply, ← hkc, ← mul_apply_eq_comp, ← TauCeti.expUnit_coe,
        ← Units.val_mul, mul_assoc, inv_mul_cancel_left]
    simpa only [Units.smul_def, ContinuousLinearMap.smul_def, Function.comp_apply, h] using
      hlimk.inv.smul (huy.comp hφ.tendsto_atTop)
  have h2 : Tendsto (fun n ↦ r ((c (φ n) : V →L[ℝ] V) v)) atTop
      (𝓝 (r (((k₀⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) y))) :=
    ((hr.tendsto _).comp h1).congr fun n ↦
      Submodule.toMinimalVector_exp_apply (isSelfAdjoint h𝔱) (hA _) _
  have h3 : Tendsto (fun n ↦ r ((c (φ n) : V →L[ℝ] V) v)) atTop (𝓝 (r ((c₀ : V →L[ℝ] V) v))) :=
    (hr.tendsto _).comp <| by
      simpa only [Units.smul_def, ContinuousLinearMap.smul_def] using
        hlimc.smul (tendsto_const_nhds (x := v))
  rw [tendsto_nhds_unique h3 h2]
  exact toMinimalVector_mem h𝔱 hY hYG
    (apply_mem_of_mapsTo hYG (inv_mem (mem_inf.1 hk₀).1) hy)

namespace IsRealReductiveLinearGroup

/-- **One-parameter subgroups detect orbit closures.** Let `G` be a real reductive linear group on a
finite-dimensional real inner product space. If a closed `G`-invariant set `Y` meets the closure of
the orbit of `v`, then for some `A` in the symmetric part of `G` the vectors `exp (t A) v` converge,
as `t → ∞`, to a point of `Y`. -/
theorem exists_tendsto_mem_of_closure_orbit_inter_nonempty (hG : G.IsRealReductiveLinearGroup)
    (hY : IsClosed Y) (hYG : ∀ g : G, MapsTo (g • ·) Y Y)
    (hv : (_root_.closure (MulAction.orbit G v) ∩ Y).Nonempty) :
    ∃ A ∈ G.symmetricPart, ∃ w ∈ Y, Tendsto (fun t : ℝ ↦ exp (t • A) v) atTop (𝓝 w) := by
  obtain ⟨𝔱, h𝔱, -⟩ := Submodule.exists_isMaximalAbelianIn_mem G.symmetricPartSubmodule.zero_mem
  obtain ⟨c, hc, hcY⟩ := exists_toMinimalVector_mem hG h𝔱 hY hYG hv
  obtain ⟨hcG, -⟩ := mem_inf.1 hc
  obtain ⟨A, hA, w, hw, hlim⟩ := Submodule.exists_tendsto_exp_smul_apply_mem_orbit_toMinimalVector
    (isSelfAdjoint h𝔱) (pairwise_commute h𝔱) ((c : V →L[ℝ] V) v)
  have hwY : w ∈ Y := by
    rw [Submodule.orbit_expSubgroup] at hw
    obtain ⟨B, hB, rfl⟩ := hw
    beta_reduce
    rw [← TauCeti.expUnit_coe]
    exact apply_mem_of_mapsTo hYG
      (expUnit_mem_of_mem_symmetricPart (mem_symmetricPartSubmodule.1 (h𝔱.le hB))) hcY
  -- Conjugate `A` by `c⁻¹`.
  refine ⟨((c⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) * A * c, ?_, _,
    apply_mem_of_mapsTo hYG (inv_mem hcG) hwY,
    ((((c⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V).continuous.tendsto _).comp hlim).congr fun t ↦ ?_⟩
  · have h := conj_mem_symmetricPart (inv_mem hc) (mem_symmetricPartSubmodule.1 (h𝔱.le hA))
    rwa [inv_inv] at h
  · have h : t • (((c⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) * A * c) =
        ((c⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) * (t • A) * c := by
      rw [mul_smul_comm, smul_mul_assoc]
    simp only [h, ← TauCeti.expUnit_coe, TauCeti.expUnit_units_conj', Units.val_mul,
      mul_apply_eq_comp, Function.comp_apply]

/-- If the closed orbit of `w` lies in the closure of the orbit of `v`, it contains every minimal
vector of this closure. -/
private theorem mem_orbit_of_mem_closure (hG : G.IsRealReductiveLinearGroup)
    (hw : IsClosed (MulAction.orbit G w)) (hwv : w ∈ _root_.closure (MulAction.orbit G v)) {z : V}
    (hz : z ∈ G.minimalVectors) (hzv : z ∈ _root_.closure (MulAction.orbit G v)) :
    z ∈ MulAction.orbit G w := by
  obtain ⟨𝔱, h𝔱, -⟩ := Submodule.exists_isMaximalAbelianIn_mem G.symmetricPartSubmodule.zero_mem
  set r := 𝔱.toMinimalVector (isSelfAdjoint h𝔱) (pairwise_commute h𝔱)
  have hr : Continuous r := Submodule.continuous_toMinimalVector (isSelfAdjoint h𝔱)
  obtain ⟨u, hu, huz⟩ := mem_closure_iff_seq_limit.1 hzv
  -- The orbit of `w` meets the closure of the orbit of every `u n`, which is that of `v`.
  have h (n : ℕ) : ∃ c ∈ G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ,
      r ((c : V →L[ℝ] V) (u n)) ∈ MulAction.orbit G w :=
    exists_toMinimalVector_mem hG h𝔱 hw (MulAction.mapsTo_smul_orbit · w)
      ⟨w, by rwa [MulAction.orbit_eq_iff.2 (hu n)], MulAction.mem_orbit_self w⟩
  choose c hc hcw using h
  obtain ⟨c₀, hc₀, φ, hφ, hlim⟩ :=
    (ContinuousLinearMap.isCompact_inf_unitarySubgroup_of_isClosed hG.isClosed).tendsto_subseq
      (x := c) hc
  have h1 : Tendsto (fun n ↦ r ((c (φ n) : V →L[ℝ] V) (u (φ n)))) atTop
      (𝓝 (r ((c₀ : V →L[ℝ] V) z))) :=
    (hr.tendsto _).comp <| by
      simpa only [Units.smul_def, ContinuousLinearMap.smul_def, Function.comp_apply] using
        hlim.smul (huz.comp hφ.tendsto_atTop)
  have h2 := hw.mem_of_tendsto h1 (.of_forall fun n ↦ hcw _)
  have h3 : r ((c₀ : V →L[ℝ] V) z) = (c₀ : V →L[ℝ] V) z :=
    toMinimalVector_eq_self h𝔱 (apply_mem_minimalVectors hz hc₀)
  rw [h3] at h2
  have h4 := apply_mem_of_mapsTo (MulAction.mapsTo_smul_orbit · w) (inv_mem (mem_inf.1 hc₀).1) h2
  rwa [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self] at h4

/-- **The closure of every orbit contains exactly one closed orbit**, for a real reductive linear
group on a finite-dimensional real inner product space. -/
theorem existsUnique_isClosed_orbit_subset_closure (hG : G.IsRealReductiveLinearGroup) (v : V) :
    ∃! O : Set V, (∃ w, O = MulAction.orbit G w ∧ IsClosed O) ∧
      O ⊆ _root_.closure (MulAction.orbit G v) := by
  obtain ⟨m, hm, hmin, -⟩ := G.exists_mem_closure_orbit_mem_minimalVectors_forall_norm_le v
  refine ⟨MulAction.orbit G m, ⟨⟨m, rfl, hG.isClosed_orbit_of_mem_minimalVectors hmin⟩,
    _root_.subset_closure.trans (MulAction.closure_orbit_subset_closure_orbit hm)⟩, ?_⟩
  rintro _ ⟨⟨w, rfl, hw⟩, hwv⟩
  exact (MulAction.orbit_eq_iff.2 (hG.mem_orbit_of_mem_closure hw
    (hwv (MulAction.mem_orbit_self w)) hmin hm)).symm

/-- **The closed orbit in the closure of an orbit contains the vectors of least norm of the
closure.** -/
theorem mem_orbit_of_forall_norm_le (hG : G.IsRealReductiveLinearGroup)
    (hw : IsClosed (MulAction.orbit G w)) (hwv : w ∈ _root_.closure (MulAction.orbit G v)) {z : V}
    (hzv : z ∈ _root_.closure (MulAction.orbit G v))
    (hz : ∀ u ∈ _root_.closure (MulAction.orbit G v), ‖z‖ ≤ ‖u‖) : z ∈ MulAction.orbit G w :=
  hG.mem_orbit_of_mem_closure hw hwv (mem_minimalVectors_of_forall_norm_le fun g hg ↦ hz _
    (map_mem_closure (g : V →L[ℝ] V).continuous hzv fun _ hu ↦
      apply_mem_of_mapsTo (MulAction.mapsTo_smul_orbit · v) hg hu)) hzv

/-- The minimal vectors in the closure of an orbit form one orbit of the group of isometries in
`G`. -/
theorem closure_orbit_inter_minimalVectors (hG : G.IsRealReductiveLinearGroup)
    (hw : w ∈ _root_.closure (MulAction.orbit G v) ∩ G.minimalVectors) :
    _root_.closure (MulAction.orbit G v) ∩ G.minimalVectors =
      MulAction.orbit (G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ : Subgroup (V →L[ℝ] V)ˣ) w := by
  obtain ⟨hwv, hwmin⟩ := hw
  rw [← hG.hasPolarDecomposition.orbit_inter_minimalVectors ⟨MulAction.mem_orbit_self w, hwmin⟩]
  refine Subset.antisymm (fun z hz ↦ ⟨hG.mem_orbit_of_mem_closure
    (hG.isClosed_orbit_of_mem_minimalVectors hwmin) hwv hz.2 hz.1, hz.2⟩) ?_
  exact inter_subset_inter_left _
    (_root_.subset_closure.trans (MulAction.closure_orbit_subset_closure_orbit hwv))

/-- **A closed orbit in the closure is reached along a one-parameter subgroup.** Let `G` be a real
reductive linear group on a finite-dimensional real inner product space. If the orbit of `v` is not
closed, then for some `A` in the symmetric part of `G` the vectors `exp (t A) v` converge, as
`t → ∞`, to a vector `w` whose orbit is closed; in particular `w` is not in the orbit of `v`. -/
theorem exists_tendsto_isClosed_orbit (hG : G.IsRealReductiveLinearGroup)
    (hv : ¬ IsClosed (MulAction.orbit G v)) :
    ∃ A ∈ G.symmetricPart, ∃ w, Tendsto (fun t : ℝ ↦ exp (t • A) v) atTop (𝓝 w) ∧
      IsClosed (MulAction.orbit G w) ∧ w ∉ MulAction.orbit G v := by
  obtain ⟨m, hm, hmin, -⟩ := G.exists_mem_closure_orbit_mem_minimalVectors_forall_norm_le v
  have hmc := hG.isClosed_orbit_of_mem_minimalVectors hmin
  obtain ⟨A, hA, w, hw, hlim⟩ := hG.exists_tendsto_mem_of_closure_orbit_inter_nonempty hmc
    (MulAction.mapsTo_smul_orbit · m) ⟨m, hm, MulAction.mem_orbit_self m⟩
  have hwc : IsClosed (MulAction.orbit G w) := by rwa [MulAction.orbit_eq_iff.2 hw]
  exact ⟨A, hA, w, hlim, hwc, fun h ↦ hv (by rwa [← MulAction.orbit_eq_iff.2 h])⟩

end IsRealReductiveLinearGroup

end Subgroup
