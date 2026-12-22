/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Calculus.GraphFlattening.Basic
public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Embedded submanifolds of a normed space near a point

For a subset `A` of a real normed space `E`, this file gives a necessary and two sufficient
conditions for `A` to be a `C^r` embedded `k`-submanifold near `x`
(`TauCeti.IsEmbeddedSubmanifoldAt`).

* **Tangent space.** If `A` is a `C^r` embedded `k`-submanifold near `x ∈ A`, with `1 ≤ r`, there is
  a `k`-dimensional subspace that contains the one-sided velocities at `x` of all curves in `A`, and
  each of its vectors is the velocity of a `C^r` curve in `A`
  (`TauCeti.IsEmbeddedSubmanifoldAt.exists_tangentSpace`). So `A` is not a submanifold at `x` if it
  contains curves leaving `x` with more than `k` linearly independent velocities
  (`TauCeti.IsEmbeddedSubmanifoldAt.card_le_of_linearIndependent`): a crossing point or a corner is
  singular.
* **Affine subspaces** are submanifolds near each point
  (`AffineSubspace.isEmbeddedSubmanifoldAt`).
* **Graphs** of `C^r` functions are `C^r` submanifolds near each point
  (`ContDiff.isEmbeddedSubmanifoldAt_graph`).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ∞ω} {k : ℕ} {A : Set E} {x : E}

/-- In a normed space, an open partial homeomorphism that is `C^r` in both directions, `1 ≤ r`, has
mutually inverse derivatives. -/
private theorem exists_equiv_hasFDerivAt {φ : OpenPartialHomeomorph E E} (hr : 1 ≤ r)
    (hφ : ContDiffOn ℝ r φ φ.source) (hφ' : ContDiffOn ℝ r φ.symm φ.target) (hx : x ∈ φ.source) :
    ∃ D : E ≃L[ℝ] E, HasFDerivAt φ (D : E →L[ℝ] E) x ∧
      HasFDerivAt φ.symm (D.symm : E →L[ℝ] E) (φ x) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have h1 := ((hφ.contDiffAt (φ.open_source.mem_nhds hx)).differentiableAt hr0).hasFDerivAt
  have h2 := ((hφ'.contDiffAt
    (φ.open_target.mem_nhds (φ.map_source hx))).differentiableAt hr0).hasFDerivAt
  have h12 := (h2.comp x h1).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq (φ.eventually_left_inverse hx))
  rw [← φ.left_inv hx] at h1
  have h21 := (h1.comp (φ x) h2).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (φ.eventually_right_inverse (φ.map_source hx)))
  rw [φ.left_inv hx] at h1 h21
  exact ⟨.ofContinuousLinearMap _ _ h21 h12, h1, h2⟩

/-- **The tangent space of a submanifold at a point.** If `A ⊆ E` is near `x ∈ A` a `C^r` embedded
`k`-submanifold, `1 ≤ r`, there is a `k`-dimensional subspace `T` of `E` such that every `v ∈ T` is
the velocity at `x` of a curve in `A` of class `C^r`, and such that the one-sided velocity at `x` of
every curve in `A` lies in `T`. -/
theorem IsEmbeddedSubmanifoldAt.exists_tangentSpace (h : IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k A x)
    (hr : 1 ≤ r) (hx : x ∈ A) :
    ∃ T : Submodule ℝ E, Module.rank ℝ T = k ∧
      (∀ v ∈ T, ∃ γ : ℝ → E, γ 0 = x ∧ ContDiffAt ℝ r γ 0 ∧ HasDerivAt γ v 0 ∧
        ∀ᶠ t in 𝓝 0, γ t ∈ A) ∧
      ∀ (γ : ℝ → E) (v : E), γ 0 = x → HasDerivWithinAt γ v (Ioi 0) 0 →
        (∀ᶠ t in 𝓝[>] 0, γ t ∈ A) → v ∈ T := by
  obtain ⟨L, φ, hL, hxφ, hA, hφ, hφ'⟩ := isEmbeddedSubmanifoldAt_iff.1 h
  rw [contMDiffOn_iff_contDiffOn] at hφ hφ'
  obtain ⟨D, hD, hD'⟩ := exists_equiv_hasFDerivAt hr hφ hφ' hxφ
  have hxL : φ x ∈ L := (hA.mem_iff hxφ).1 hx
  refine ⟨L.map (D.symm : E →ₗ[ℝ] E), ?_, ?_, fun γ v h0 hγ hγA ↦ ?_⟩
  · rw [← hL]
    exact (Submodule.equivMapOfInjective _ D.symm.injective L).symm.rank_eq
  · rintro _ ⟨w, hw, rfl⟩
    have hc : ContDiffAt ℝ r (fun t : ℝ ↦ φ x + t • w) 0 := by fun_prop
    have hd : HasDerivAt (fun t : ℝ ↦ φ x + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (φ x)
    have h0 : φ x + (0 : ℝ) • w = φ x := by simp
    have hT : φ x + (0 : ℝ) • w ∈ φ.target := by rw [h0]; exact φ.map_source hxφ
    refine ⟨fun t ↦ φ.symm (φ x + t • w), by simp [φ.left_inv hxφ], ?_, ?_, ?_⟩
    · exact (hφ'.contDiffAt (φ.open_target.mem_nhds hT)).comp (0 : ℝ) hc
    · rw [← h0] at hD'
      exact hD'.comp_hasDerivAt (0 : ℝ) hd
    · filter_upwards [hc.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds hT)] with t ht
      rw [hA.mem_iff (φ.map_target ht), φ.right_inv ht]
      exact L.add_mem hxL (L.smul_mem t hw)
  · -- In the chart the curve runs in `L`, so its velocity is in the closed subspace `L`.
    refine ⟨D v, ?_, D.symm_apply_apply v⟩
    have : FiniteDimensional ℝ L := Module.rank_lt_aleph0_iff.1 (hL ▸ Cardinal.natCast_lt_aleph0)
    rw [← h0] at hD hxφ hxL
    have hγφ : HasDerivWithinAt (φ ∘ γ) (D v) (Ioi 0) 0 := hD.comp_hasDerivWithinAt 0 hγ
    refine L.isClosed_of_finiteDimensional.mem_of_tendsto
      ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hγφ) ?_
    filter_upwards [hγA, hγ.continuousWithinAt.preimage_mem_nhdsWithin
      (φ.open_source.mem_nhds hxφ)] with t htA ht
    exact L.smul_mem _ (L.sub_mem ((hA.mem_iff ht).1 htA) hxL)

/-- If `A ⊆ E` is near `x ∈ A` a `C^r` embedded `k`-submanifold, `1 ≤ r`, then at most `k` curves in
`A` can leave `x` with linearly independent velocities. -/
theorem IsEmbeddedSubmanifoldAt.card_le_of_linearIndependent {ι : Type*} [Fintype ι]
    (h : IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k A x) (hr : 1 ≤ r) (hx : x ∈ A) {v : ι → E}
    (hv : LinearIndependent ℝ v) {γ : ι → ℝ → E} (h0 : ∀ i, γ i 0 = x)
    (hγ : ∀ i, HasDerivWithinAt (γ i) (v i) (Ioi 0) 0)
    (hγA : ∀ i, ∀ᶠ t in 𝓝[>] 0, γ i t ∈ A) : Fintype.card ι ≤ k := by
  obtain ⟨T, hT, -, hvel⟩ := h.exists_tangentSpace hr hx
  have hvT (i : ι) : v i ∈ T := hvel (γ i) (v i) (h0 i) (hγ i) (hγA i)
  have hc := (LinearIndependent.of_comp (v := fun i ↦ (⟨v i, hvT i⟩ : T))
    T.subtype hv).cardinal_lift_le_rank
  rw [hT, Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_natCast] at hc
  exact_mod_cast hc

end Tangent

/-- An affine subspace whose direction has dimension `k` is a `C^r` embedded `k`-submanifold near
each of its points. -/
theorem _root_.AffineSubspace.isEmbeddedSubmanifoldAt {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {k : ℕ} (Q : AffineSubspace 𝕜 E)
    (hQ : Module.rank 𝕜 Q.direction = k) (r : ℕ∞ω) {x : E} (hx : x ∈ Q) :
    IsEmbeddedSubmanifoldAt 𝓘(𝕜, E) r k (Q : Set E) x := by
  refine isEmbeddedSubmanifoldAt_iff.2 ⟨Q.direction,
    (Homeomorph.subRight x).toOpenPartialHomeomorph, hQ, mem_univ _,
    isSliceChart_iff.2 fun y _ ↦ ?_, ?_, ?_⟩
  · exact (AffineSubspace.vsub_right_mem_direction_iff_mem hx y).symm
  · exact (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn
  · exact (contDiff_id.add contDiff_const).contMDiff.contMDiffOn

/-- The graph `{(f y, y)}` of a `C^r` function `f` on a `k`-dimensional normed space is a `C^r`
embedded `k`-submanifold near each point. -/
theorem _root_.ContDiff.isEmbeddedSubmanifoldAt_graph {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {r : ℕ∞ω} {k : ℕ} {f : F → ℝ} (hf : ContDiff ℝ r f)
    (hF : Module.rank ℝ F = k) (x : WithLp 2 (ℝ × F)) :
    IsEmbeddedSubmanifoldAt 𝓘(ℝ, WithLp 2 (ℝ × F)) r k {y | y.fst = f y.snd} x := by
  refine isEmbeddedSubmanifoldAt_iff.2 ⟨(WithLp.fstL 2 ℝ ℝ F).ker,
    (graphFlattening f hf.continuous).toOpenPartialHomeomorph, ?_, mem_univ _,
    isSliceChart_iff.2 fun y _ ↦ ?_, (contDiff_graphFlattening hf).contMDiff.contMDiffOn,
    (contDiff_graphFlattening_symm hf).contMDiff.contMDiffOn⟩
  · -- The second coordinate identifies the hyperplane `{y | y.fst = 0}` with `F`.
    rw [← hF]
    exact LinearEquiv.rank_eq
      { toFun := fun y ↦ (y : WithLp 2 (ℝ × F)).snd
        invFun := fun z ↦ ⟨WithLp.toLp 2 (0, z), by simp⟩
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        left_inv := fun y ↦ by
          have hy : (y : WithLp 2 (ℝ × F)).fst = 0 := by simpa using y.property
          exact Subtype.ext ((WithLp.ext_iff 2).2 (Prod.ext hy.symm rfl))
        right_inv := fun _ ↦ by simp }
  · simp [sub_eq_zero]

end TauCeti
