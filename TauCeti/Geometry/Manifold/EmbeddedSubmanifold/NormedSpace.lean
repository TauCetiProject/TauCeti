/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.TangentCone.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Calculus.TangentCone.Chart

/-!
# Embedded submanifolds of a normed space near a point

For a subset `A` of a normed space `E`, this file gives a necessary and two sufficient conditions
for `A` to be a `C^r` embedded `k`-submanifold near `x` (`TauCeti.IsEmbeddedSubmanifoldAt`).

* **Tangent space.** If `A` is a `C^r` embedded `k`-submanifold near `x ∈ A`, with `1 ≤ r` and
  complete scalars `𝕜`, then the tangent cone `tangentConeAt 𝕜 A x` is a `k`-dimensional subspace,
  and each of its vectors is the velocity of a `C^r` curve in `A`
  (`TauCeti.IsEmbeddedSubmanifoldAt.exists_tangentSpace`). So a subset `A` of a real normed space is
  not a submanifold at `x` if it contains curves leaving `x` with more than `k` linearly independent
  velocities (`TauCeti.IsEmbeddedSubmanifoldAt.card_le_of_linearIndependent`): a crossing point or a
  corner is singular (`TauCeti.not_isEmbeddedSubmanifoldAt_one_of_linearIndependent`).
* **Affine subspaces** are submanifolds near each of their points
  (`AffineSubspace.isEmbeddedSubmanifoldAt`), in particular lines
  (`TauCeti.isEmbeddedSubmanifoldAt_span_singleton`).
* **Graphs** `{(y, f y)} ⊆ F × G` of functions `f : F → G` of class `C^r` near `y` are `C^r`
  submanifolds near each point over `y` (`ContDiffOn.isEmbeddedSubmanifoldAt_graph`,
  `ContDiff.isEmbeddedSubmanifoldAt_graph`).

The condition is invariant under continuous linear equivalences between different normed spaces
(`ContinuousLinearEquiv.isEmbeddedSubmanifoldAt_preimage_iff`), for example between `F × G` and
`WithLp 2 (F × G)`.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

section Tangent

variable {r : ℕ∞ω} {k : ℕ}

/-- **The tangent space of a submanifold at a point.** If `A ⊆ E` is near `x ∈ A` a `C^r` embedded
`k`-submanifold, `1 ≤ r`, then its tangent cone at `x` is a `k`-dimensional subspace `T` of `E`, and
every `v ∈ T` is the velocity at `x` of a curve in `A` of class `C^r`. -/
theorem IsEmbeddedSubmanifoldAt.exists_tangentSpace {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {A : Set E} {x : E}
    (h : IsEmbeddedSubmanifoldAt 𝓘(𝕜, E) r k A x) (hr : 1 ≤ r) (hx : x ∈ A) :
    ∃ T : Submodule 𝕜 E, Module.rank 𝕜 T = k ∧ (T : Set E) = tangentConeAt 𝕜 A x ∧
      ∀ v ∈ T, ∃ γ : 𝕜 → E, γ 0 = x ∧ ContDiffAt 𝕜 r γ 0 ∧ HasDerivAt γ v 0 ∧
        ∀ᶠ t in 𝓝 0, γ t ∈ A := by
  obtain ⟨L, φ, hL, hxφ, hA, hφ, hφ'⟩ := isEmbeddedSubmanifoldAt_iff.1 h
  rw [contMDiffOn_iff_contDiffOn] at hφ hφ'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hφx : φ x ∈ φ.target := φ.map_source hxφ
  obtain ⟨D, hD⟩ := φ.exists_hasFDerivAt_of_chart hxφ
    ((hφ.contDiffAt (φ.open_source.mem_nhds hxφ)).differentiableAt hr0)
    ((hφ'.contDiffAt (φ.open_target.mem_nhds hφx)).differentiableAt hr0)
  have hD' : HasFDerivAt φ.symm (D.symm : E →L[𝕜] E) (φ x) :=
    φ.hasFDerivAt_symm hφx (by rwa [φ.left_inv hxφ])
  have : FiniteDimensional 𝕜 L := Module.rank_lt_aleph0_iff.1 (hL ▸ Cardinal.natCast_lt_aleph0)
  refine ⟨L.comap (D : E →ₗ[𝕜] E), ?_, ?_, fun v hv ↦ ?_⟩
  · rw [← hL]
    exact (congrArg (fun S : Submodule 𝕜 E ↦ Module.rank 𝕜 S)
      (Submodule.comap_equiv_eq_map_symm D.toLinearEquiv L)).trans
        (rank_map_eq D.symm.injective L)
  · rw [hA.tangentConeAt_eq_preimage L.isClosed_of_finiteDimensional hxφ hx hD]
    exact Submodule.comap_coe _ _
  · -- The curve is the image under `φ⁻¹` of the line through `φ x` with velocity `D v`.
    have hc : ContDiffAt 𝕜 r (fun t : 𝕜 ↦ φ x + t • D v) 0 := by fun_prop
    have hd : HasDerivAt (fun t : 𝕜 ↦ φ x + t • D v) (D v) 0 := by
      simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const (D v)).const_add (φ x)
    have h0 : φ x + (0 : 𝕜) • D v = φ x := by simp
    have hT : φ x + (0 : 𝕜) • D v ∈ φ.target := by rwa [h0]
    refine ⟨fun t ↦ φ.symm (φ x + t • D v), by simp [φ.left_inv hxφ], ?_, ?_, ?_⟩
    · exact (hφ'.contDiffAt (φ.open_target.mem_nhds hT)).comp (0 : 𝕜) hc
    · rw [← h0] at hD'
      simpa [Function.comp_def] using hD'.comp_hasDerivAt (0 : 𝕜) hd
    · filter_upwards [hc.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds hT)] with t ht
      rw [hA.mem_iff (φ.map_target ht), φ.right_inv ht]
      exact L.add_mem ((hA.mem_iff hxφ).1 hx) (L.smul_mem t (Submodule.mem_comap.1 hv))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E} {x : E}

/-- If `A ⊆ E` is near `x ∈ A` a `C^r` embedded `k`-submanifold, `1 ≤ r`, then at most `k` curves in
`A` can leave `x` with linearly independent velocities. -/
theorem IsEmbeddedSubmanifoldAt.card_le_of_linearIndependent {ι : Type*} [Fintype ι]
    (h : IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k A x) (hr : 1 ≤ r) (hx : x ∈ A) {v : ι → E}
    (hv : LinearIndependent ℝ v) {γ : ι → ℝ → E} (h0 : ∀ i, γ i 0 = x)
    (hγ : ∀ i, HasDerivWithinAt (γ i) (v i) (Ioi 0) 0)
    (hγA : ∀ i, ∀ᶠ t in 𝓝[>] 0, γ i t ∈ A) : Fintype.card ι ≤ k := by
  obtain ⟨T, hT, hTA, -⟩ := h.exists_tangentSpace hr hx
  have hvT (i : ι) : v i ∈ T := by
    rw [← SetLike.mem_coe, hTA]
    exact tangentConeAt_mono_field ((hγ i).Ici_of_Ioi.mem_posTangentConeAt (h0 i) (hγA i))
  have hc := (LinearIndependent.of_comp (v := fun i ↦ (⟨v i, hvT i⟩ : T))
    T.subtype hv).cardinal_lift_le_rank
  rw [hT, Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_natCast] at hc
  exact_mod_cast hc

/-- A set that contains two half-lines from `x` in linearly independent directions, near `x`, is not
a curve near `x`, whatever the class `r ≥ 1`. -/
theorem not_isEmbeddedSubmanifoldAt_one_of_linearIndependent {a b : E} (hr : 1 ≤ r) (hx : x ∈ A)
    (hab : LinearIndependent ℝ ![a, b]) (ha : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • a ∈ A)
    (hb : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • b ∈ A) : ¬ IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r 1 A x := by
  intro h
  have hc := h.card_le_of_linearIndependent hr hx hab
    (γ := fun i t ↦ x + t • ![a, b] i) (fun i ↦ by simp)
    (fun i ↦ by
      simpa using ((hasDerivWithinAt_id (0 : ℝ) (Ioi 0)).smul_const (![a, b] i)).const_add x)
    (fun i ↦ by
      fin_cases i
      · exact ha
      · exact hb)
  simp at hc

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

/-- The line `𝕜u`, `u ≠ 0`, is a `C^r` curve near each of its points. -/
theorem isEmbeddedSubmanifoldAt_span_singleton {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {u x : E} (hu : u ≠ 0) (r : ℕ∞ω) (hx : x ∈ 𝕜 ∙ u) :
    IsEmbeddedSubmanifoldAt 𝓘(𝕜, E) r 1 (𝕜 ∙ u : Set E) x := by
  refine (𝕜 ∙ u).toAffineSubspace.isEmbeddedSubmanifoldAt ?_ r hx
  rw [Submodule.toAffineSubspace_direction, Nat.cast_one]
  exact Module.rank_eq_one_iff_finrank_eq_one.2 (finrank_span_singleton hu)

section Linear

variable {𝕜 E E' F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {r : ℕ∞ω} {k : ℕ}

/-- The preimage of a submanifold under a continuous linear equivalence is a submanifold. -/
theorem IsEmbeddedSubmanifoldAt.preimage_continuousLinearEquiv {A : Set E'} (e : E ≃L[𝕜] E')
    {x : E} (h : IsEmbeddedSubmanifoldAt 𝓘(𝕜, E') r k A (e x)) :
    IsEmbeddedSubmanifoldAt 𝓘(𝕜, E) r k (e ⁻¹' A) x := by
  obtain ⟨L, φ, hL, hx, hA, hφ, hφ'⟩ := isEmbeddedSubmanifoldAt_iff.1 h
  rw [contMDiffOn_iff_contDiffOn] at hφ hφ'
  refine isEmbeddedSubmanifoldAt_iff.2 ⟨L.map (e.symm : E' →ₗ[𝕜] E),
    (e.toHomeomorph.transOpenPartialHomeomorph φ).transHomeomorph e.symm.toHomeomorph, ?_, hx,
    isSliceChart_iff.2 fun y hy ↦ ?_, ?_, ?_⟩
  · have := (e.symm.toLinearEquiv.submoduleMap L).lift_rank_eq
    rw [hL, Cardinal.lift_natCast] at this
    exact Cardinal.lift_eq_natCast_iff.1 this.symm
  · refine (hA.mem_iff (y := e y) hy).trans ?_
    exact (e.symm.injective.mem_set_image (s := (L : Set E')) (a := φ (e y))).symm
  · exact (e.symm.contDiff.comp_contDiffOn
      (hφ.comp e.contDiff.contDiffOn fun y hy ↦ hy)).contMDiffOn
  · exact (e.symm.contDiff.comp_contDiffOn
      (hφ'.comp e.contDiff.contDiffOn fun y hy ↦ hy)).contMDiffOn

/-- **Invariance under continuous linear equivalences**, between spaces that may be different. -/
theorem _root_.ContinuousLinearEquiv.isEmbeddedSubmanifoldAt_preimage_iff {A : Set E'}
    (e : E ≃L[𝕜] E') {x : E} :
    IsEmbeddedSubmanifoldAt 𝓘(𝕜, E) r k (e ⁻¹' A) x ↔
      IsEmbeddedSubmanifoldAt 𝓘(𝕜, E') r k A (e x) := by
  refine ⟨fun h ↦ ?_, .preimage_continuousLinearEquiv e⟩
  rw [← e.symm_apply_apply x] at h
  simpa [← preimage_comp] using h.preimage_continuousLinearEquiv e.symm

/-- The graph `{(y, f y)}` of a function `f : F → G` that is `C^r` on an open subset `U` of a
`k`-dimensional normed space `F` is a `C^r` embedded `k`-submanifold of `F × G` near each point over
`U`. -/
theorem _root_.ContDiffOn.isEmbeddedSubmanifoldAt_graph {f : F → G} {U : Set F}
    (hf : ContDiffOn 𝕜 r f U) (hU : IsOpen U) (hF : Module.rank 𝕜 F = k) {x : F × G}
    (hx : x.1 ∈ U) : IsEmbeddedSubmanifoldAt 𝓘(𝕜, F × G) r k {p | p.2 = f p.1} x := by
  have hfst : ContDiffOn 𝕜 r (fun p : F × G ↦ f p.1) (U ×ˢ univ) :=
    hf.comp contDiff_fst.contDiffOn fun p hp ↦ hp.1
  have h1 : ContDiffOn 𝕜 r (fun p : F × G ↦ (p.1, p.2 - f p.1)) (U ×ˢ univ) :=
    contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.sub hfst)
  have h2 : ContDiffOn 𝕜 r (fun p : F × G ↦ (p.1, p.2 + f p.1)) (U ×ˢ univ) :=
    contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.add hfst)
  -- The chart `(y, z) ↦ (y, z - f y)` flattens the graph onto `F × 0`.
  let φ : OpenPartialHomeomorph (F × G) (F × G) :=
    { toFun := fun p ↦ (p.1, p.2 - f p.1)
      invFun := fun p ↦ (p.1, p.2 + f p.1)
      source := U ×ˢ univ
      target := U ×ˢ univ
      map_source' := fun _ hp ↦ ⟨hp.1, mem_univ _⟩
      map_target' := fun _ hp ↦ ⟨hp.1, mem_univ _⟩
      left_inv' := fun _ _ ↦ by simp
      right_inv' := fun _ _ ↦ by simp
      open_source := hU.prod isOpen_univ
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := h1.continuousOn
      continuousOn_invFun := h2.continuousOn }
  refine isEmbeddedSubmanifoldAt_iff.2 ⟨LinearMap.range (LinearMap.inl 𝕜 F G), φ, ?_,
    ⟨hx, mem_univ _⟩, isSliceChart_iff.2 fun p _ ↦ ?_, h1.contMDiffOn, h2.contMDiffOn⟩
  · have := lift_rank_range_of_injective (LinearMap.inl 𝕜 F G) LinearMap.inl_injective
    rw [hF, Cardinal.lift_natCast] at this
    exact Cardinal.lift_eq_natCast_iff.1 this
  · simp [φ, LinearMap.range_inl, sub_eq_zero]

/-- The graph `{(y, f y)}` of a `C^r` function `f : F → G` on a `k`-dimensional normed space `F` is
a `C^r` embedded `k`-submanifold of `F × G` near each point. -/
theorem _root_.ContDiff.isEmbeddedSubmanifoldAt_graph {f : F → G} (hf : ContDiff 𝕜 r f)
    (hF : Module.rank 𝕜 F = k) (x : F × G) :
    IsEmbeddedSubmanifoldAt 𝓘(𝕜, F × G) r k {p | p.2 = f p.1} x :=
  hf.contDiffOn.isEmbeddedSubmanifoldAt_graph isOpen_univ hF (mem_univ _)

end Linear

end TauCeti
