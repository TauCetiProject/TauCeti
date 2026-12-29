/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Stage
import Mathlib.Data.Finsupp.Encodable
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Geometry.Lie.InvariantVectorField.Frame
import TauCeti.Geometry.Manifold.VectorField.Frame.Complete
import TauCeti.Topology.Algebra.Group.Metrizable

/-!
# Functions of uniform moderate growth with fixed level and exponent form a Fréchet space

Let `G` be a finite-dimensional real Lie group, `D` a topological group, `H` a height on `G × D`,
`Γ` a subgroup of `G × D`, `J` an open subgroup of `D` and `N` a real number. This file proves that
`UniformGrowthStage I H Γ J N`, the space of functions of level `J` which are left invariant under
`Γ` and whose derivatives are bounded by multiples of `H ^ N`, is metrizable, and that it is
complete if the model with corners of `G` is boundaryless. It is also locally convex, so in that
case it is a Fréchet space.

The topology is metrizable since the enveloping algebra has a countable basis, by the
Poincaré–Birkhoff–Witt theorem.

For the completeness let `(fₙ)` be Cauchy for all seminorms `sup_x ‖R(u) f x‖ / H x ^ N`. Since `H`
is bounded on compact sets, on each slice `G × {t}` the iterated derivatives along the
left-invariant vector fields of a basis of the Lie algebra are uniformly Cauchy on compact sets.
Hence the slices converge to smooth functions, together with all these derivatives
(`IsLocalFrameOn.exists_contMDiff_tendstoUniformlyOn_frameDerivWord`). The invariance under `J` and
`Γ` and the growth estimates pass to the pointwise limit.

The level must be open: without a common open level the limit need not have finite level.

## Main results

* `TauCeti.UniformGrowthStage.instMetrizableSpace`: the topology of the stage is metrizable.
* `TauCeti.UniformGrowthStage.completeSpace`: the stage of an open level is complete, for a
  boundaryless model with corners.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §§2.5.7–2.5.8, p. 18.
-/

public section

open Asymptotics Filter Function Topology
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

open adelicSmoothFunctions _root_.TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniformGrowthStage

variable [FiniteDimensional ℝ E] {H : GroupHeight (G × D)} {Γ : Subgroup (G × D)} {J : Subgroup D}
  {N : ℝ}

/-- For a finite-dimensional Lie algebra the topology of the stage is first countable, since the
enveloping algebra has countable dimension. -/
instance instFirstCountableTopology : FirstCountableTopology (UniformGrowthStage I H Γ J N) := by
  let b := (Module.finBasis ℝ (GroupLieAlgebra I G)).baseChange ℂ
  exact (withSeminorms_of_span_eq_top b.pbwBasis.span_eq).firstCountableTopology

/-- **For a finite-dimensional Lie algebra the topology of the stage is metrizable.** -/
instance instMetrizableSpace : TopologicalSpace.MetrizableSpace (UniformGrowthStage I H Γ J N) :=
  IsTopologicalAddGroup.metrizableSpace _

/-- The derivative of a difference, evaluated at a point. -/
private theorem representation_sub_apply
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f g : adelicSmoothFunctions I G D) (x : G × D) :
    (representation ℂ _ (adelicSmoothFunctions I G D) u (f - g)).val x =
      (representation ℂ _ (adelicSmoothFunctions I G D) u f).val x -
        (representation ℂ _ (adelicSmoothFunctions I G D) u g).val x := by
  simp

/-- A sequence which is Cauchy for the seminorms of the monomials in a basis has a limit in
`adelicSmoothFunctions I G D`, and the derivatives along the monomials converge pointwise. -/
private theorem exists_tendsto [I.Boundaryless] (hJ : IsOpen (J : Set D)) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (GroupLieAlgebra I G)) (f : ℕ → UniformGrowthStage I H Γ J N)
    (hf : ∀ w : List (Fin n), ∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ m ≥ K,
      seminorm (pbwMonomial ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (fun j ↦ 1 ⊗ₜ[ℝ] b j) w)
        (f k - f m) < ε) :
    ∃ h : adelicSmoothFunctions I G D, h.val ∈ level I G J ∧ ∀ w x, Tendsto
      (fun k ↦ (representation ℂ _ (adelicSmoothFunctions I G D)
        (pbwMonomial ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (fun j ↦ 1 ⊗ₜ[ℝ] b j) w)
          (toSmooth I H Γ J N (f k))).val x) atTop
      (𝓝 ((representation ℂ _ (adelicSmoothFunctions I G D)
        (pbwMonomial ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (fun j ↦ 1 ⊗ₜ[ℝ] b j) w) h).val x)) := by
  -- The derivatives of every slice are uniformly Cauchy on compact sets.
  have hc (t : D) (w : List (Fin n)) (K : Set G) (hK : IsCompact K) :
      UniformCauchySeqOn (fun k ↦ frameDerivWord I (fun j ↦ mulInvariantVectorField (b j)) w
        (slice I G t (toSmooth I H Γ J N (f k)))) atTop K := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (f := fun x ↦ H (x, t) ^ N) ((H.continuous.comp (Continuous.prodMk_left t)).rpow_const
        fun x ↦ Or.inl (H.pos _).ne').continuousOn
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hBδ⟩ := exists_pos_mul_lt hε B
    obtain ⟨k₀, hk₀⟩ := hf w δ hδ
    refine ⟨k₀, fun k hk m hm x hx ↦ lt_of_le_of_lt ?_ hBδ⟩
    have h := norm_representation_le
      (pbwMonomial ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (fun j ↦ 1 ⊗ₜ[ℝ] b j) w) (f k - f m) (x, t)
    rw [map_sub, representation_sub_apply] at h
    simp only [← slice_representation_pbwMonomial, dist_eq_norm, slice_apply]
    refine h.trans ?_
    rw [mul_comm]
    exact mul_le_mul ((Real.le_norm_self _).trans (hB x hx)) (hk₀ k hk m hm).le (apply_nonneg _ _)
      ((norm_nonneg _).trans (hB x hx))
  choose h hh hlim using fun t ↦ (isLocalFrameOn_mulInvariantVectorField b)
    |>.exists_contMDiff_tendstoUniformlyOn_frameDerivWord (l := atTop)
      (f := fun k ↦ slice I G t (toSmooth I H Γ J N (f k)))
      (fun k ↦ ContMDiffMap.contMDiff _) (hc t)
  have hpt (t : D) (w : List (Fin n)) (x : G) :=
    (hlim t w {x} isCompact_singleton).tendsto_at (Set.mem_singleton x)
  have hpt₀ (t : D) (x : G) :
      Tendsto (fun k ↦ (toSmooth I H Γ J N (f k)).val (x, t)) atTop (𝓝 (h t x)) := by
    simpa using hpt t [] x
  -- The limit has level `J`.
  have hlevel : (fun p : G × D ↦ h p.2 p.1) ∈ level I G J :=
    mem_level_iff.2 ⟨hh, fun x u hu ↦ mem_rightTranslationStabilizer.2 fun t ↦
      tendsto_nhds_unique (hpt₀ (t * u) x) <| (hpt₀ t x).congr fun k ↦ by
        rw [← slice_apply, ← slice_apply,
          mem_level_iff_slice_mul.1 (mem_uniformGrowthStage.1 (toSmooth_mem (f k))).1 t u hu]⟩
  let h' : adelicSmoothFunctions I G D := ⟨_, level_le ⟨J, hJ⟩ hlevel⟩
  refine ⟨h', hlevel, fun w ⟨x, t⟩ ↦ ?_⟩
  have hs : ⇑(slice I G t h') = h t := funext fun x ↦ slice_apply t h' x
  simp_rw [← slice_apply, slice_representation_pbwMonomial, hs]
  exact hpt t w x

/-- **The space of functions of uniform moderate growth with a fixed open level and a fixed exponent
is complete**, for a Lie group over a boundaryless model with corners. With `instLocallyConvexSpace`
and `instMetrizableSpace` it is a Fréchet space. -/
theorem completeSpace [I.Boundaryless] (hJ : IsOpen (J : Set D)) :
    CompleteSpace (UniformGrowthStage I H Γ J N) := by
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  let v := pbwMonomial ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (fun j ↦ 1 ⊗ₜ[ℝ] b j)
  have hb : ⇑(b.baseChange ℂ) = fun j ↦ 1 ⊗ₜ[ℝ] b j := funext (b.baseChange_apply ℂ)
  have hv : Submodule.span ℂ (Set.range v) = ⊤ :=
    top_unique <| (b.baseChange ℂ).pbwBasis.span_eq.ge.trans <| Submodule.span_mono <| by
      rintro _ ⟨n, rfl⟩
      rw [Module.Basis.pbwBasis_apply, hb]
      exact Set.mem_range_self _
  have hsem := withSeminorms_of_span_eq_top (H := H) (Γ := Γ) (J := J) (N := N) hv
  simp only [seminormFamily_apply] at hsem
  refine hsem.completeSpace_iff.2 fun f hf ↦ ?_
  obtain ⟨h, hlevel, hlim⟩ := exists_tendsto hJ b f hf
  -- The estimates for the differences `f k - f m` pass to the limit in `m`.
  have hle (w : List (Fin _)) (ε : ℝ) (hε : 0 < ε) : ∃ K, ∀ k ≥ K, ∀ x,
      ‖(representation ℂ _ (adelicSmoothFunctions I G D) (v w)
        (toSmooth I H Γ J N (f k) - h)).val x‖ ≤ ε * H x ^ N := by
    obtain ⟨K, hK⟩ := hf w ε hε
    refine ⟨K, fun k hk x ↦ ?_⟩
    rw [representation_sub_apply]
    refine le_of_tendsto (tendsto_const_nhds.sub (hlim w x)).norm ?_
    filter_upwards [eventually_ge_atTop K] with m hm
    have := (seminorm_le_iff (v w) (f k - f m)).1 (hK k hk m hm).le x
    rwa [map_sub, representation_sub_apply] at this
  have hh : h ∈ uniformGrowthStage I H Γ J N := by
    refine mem_uniformGrowthStage.2 ⟨hlevel, mem_leftInvariant_iff.2 fun γ hγ x ↦ ?_,
      mem_uniformGrowth_of_span_eq_top hv fun w ↦ ?_⟩
    · refine tendsto_nhds_unique (by simpa using hlim [] (γ * x))
        ((by simpa using hlim [] x : Tendsto _ _ (𝓝 (h.val x))).congr fun k ↦ ?_)
      exact (mem_leftInvariant_iff.1
        (mem_uniformGrowthStage.1 (toSmooth_mem (f k))).2.1 γ hγ x).symm
    · obtain ⟨K, hK⟩ := hle w 1 one_pos
      refine isBigO_of_le' ⊤ (c := seminorm (v w) (f K) + 1) fun x ↦ ?_
      have h₁ := norm_representation_le (v w) (f K) x
      have h₂ := hK K le_rfl x
      rw [representation_sub_apply] at h₂
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (H.nonneg x) N), add_mul]
      exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add h₁ h₂)
  refine ⟨mk h hh, (hsem.tendsto_nhds _ _).2 fun w ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := hle w (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop K] with k hk
  refine lt_of_le_of_lt ((seminorm_le_iff _ _).2 fun x ↦ ?_) (half_lt_self hε)
  rw [map_sub, toSmooth_mk]
  exact hK k hk x

end UniformGrowthStage

end TauCeti
