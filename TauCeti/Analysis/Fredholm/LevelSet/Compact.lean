/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import TauCeti.Analysis.Fredholm.LevelSet.Basic
import TauCeti.Analysis.Fredholm.Proper
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Topology.Maps.IsClosedEmbedding

/-!
# Compact and finite level sets of a family of Fredholm problems

Let `E` and `F` be Banach spaces, `Λ` a finite-dimensional space of parameters and
`f : E × Λ → F` a family of equations `f (x, l) = y` in the unknown `x`. This file bounds the
solution sets of the equations of the family near a compact set `Z ⊆ E × Λ` at whose points the
derivative of `f` in `x` is Fredholm.

At such a point the full derivative of `f` is Fredholm as well, since `Λ` adds only finitely many
directions (`ContinuousLinearMap.IsFredholm.coprod_of_finiteDimensional`). So `f` is proper on
arbitrarily small neighbourhoods `N` of `Z`
(`IsCompact.exists_mem_nhdsSet_forall_isCompact_inter_preimage`), and the solutions in `N` at each
fixed parameter form a compact set. If moreover the derivative in `x` at each of these solutions is
injective with closed range, the solutions are isolated, and there are only finitely many. The
neighbourhood `N` does not depend on the parameter. In a transversality argument, where the
solutions in a neighbourhood of `Z` are nondegenerate only for generic parameters, this makes the
number of solutions near `Z` finite for each generic parameter.

For a single equation, a regular level set of a Fredholm map is locally a manifold, and its small
closed pieces about a point are compact.

## Main results

* `IsCompact.exists_mem_nhdsSet_forall_isCompact_setOf_mem`: near `Z` the solutions at each
  parameter form a compact set.
* `IsCompact.exists_mem_nhdsSet_forall_finite_setOf_eq`: near `Z` there are finitely many
  solutions at each parameter at which they are nondegenerate.
* `TauCeti.eventually_isCompact_and_exists_isOpenEmbedding_levelSet`: near a regular point, small
  closed pieces of the level set are compact and small open pieces are open subsets of `𝕜ⁿ`.

## References

* S. Smale, *An infinite dimensional version of Sard's theorem*, Amer. J. Math. 87 (1965), 861–866.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix A.
-/

public section

open Metric Set Topology Function

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  {E F Λ : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [FiniteDimensional 𝕜 Λ]
  {f : E × Λ → F} {D : E × Λ → E × Λ →L[𝕜] F} {Z U : Set (E × Λ)}

/-- **Compact solution sets in a family of Fredholm problems.** Let `Λ` be finite-dimensional, let
`f : E × Λ → F` be strictly differentiable at each point of a compact set `Z`, and let its
derivative there in the direction of `E` be Fredholm. Then every neighbourhood `U` of `Z` contains a
neighbourhood `N` of `Z` such that for every compact `L ⊆ F` and every parameter `l`, the points
`x` with `(x, l) ∈ N` and `f (x, l) ∈ L` form a compact set. -/
theorem _root_.IsCompact.exists_mem_nhdsSet_forall_isCompact_setOf_mem (hZ : IsCompact Z)
    (hU : U ∈ 𝓝ˢ Z) (hf : ∀ z ∈ Z, HasStrictFDerivAt f (D z) z)
    (hD : ∀ z ∈ Z, ((D z).comp (ContinuousLinearMap.inl 𝕜 E Λ)).IsFredholm) :
    ∃ N ∈ 𝓝ˢ Z, N ⊆ U ∧ ∀ L : Set F, IsCompact L → ∀ l : Λ,
      IsCompact {x | (x, l) ∈ N ∧ f (x, l) ∈ L} := by
  have : CompleteSpace Λ := FiniteDimensional.completeSpace 𝕜 Λ
  -- Finitely many parameter directions keep the derivative Fredholm.
  have hF (z) (hz : z ∈ Z) : (D z).IsFredholm := by
    simpa using (hD z hz).coprod_of_finiteDimensional ((D z).comp (.inr 𝕜 E Λ))
  obtain ⟨N, hN, hNU, hprop⟩ := hZ.exists_mem_nhdsSet_forall_isCompact_inter_preimage hU hf
    (fun z hz ↦ (hF z hz).isClosed_range) (fun z hz ↦ (hF z hz).finite_ker)
    fun z hz ↦ (hF z hz).closedComplemented_ker
  exact ⟨N, hN, hNU, fun L hL l ↦ (isClosedEmbedding_prodMkLeft l).isCompact_preimage (hprop L hL)⟩

/-- **Finitely many nondegenerate solutions in a family of Fredholm problems.** Let `Λ` be
finite-dimensional, let `f : E × Λ → F` be strictly differentiable at each point of a compact set
`Z`, and let its derivative there in the direction of `E` be Fredholm. Then every neighbourhood `U`
of `Z` contains a neighbourhood `N` of `Z`, independent of the parameter, such that the equation
`f (x, l) = y` has finitely many solutions `x` with `(x, l) ∈ N`, for every right-hand side `y` and
every parameter `l` at which the derivative of `f (·, l)` at each of these solutions is injective
with closed range. -/
theorem _root_.IsCompact.exists_mem_nhdsSet_forall_finite_setOf_eq (hZ : IsCompact Z)
    (hU : U ∈ 𝓝ˢ Z) (hf : ∀ z ∈ Z, HasStrictFDerivAt f (D z) z)
    (hD : ∀ z ∈ Z, ((D z).comp (ContinuousLinearMap.inl 𝕜 E Λ)).IsFredholm) :
    ∃ N ∈ 𝓝ˢ Z, N ⊆ U ∧ ∀ (y : F) (l : Λ) (A : E → E →L[𝕜] F),
      (∀ x, (x, l) ∈ N → f (x, l) = y → HasFDerivAt (fun x ↦ f (x, l)) (A x) x ∧
        Injective (A x) ∧ IsClosed (range (A x))) →
      {x | (x, l) ∈ N ∧ f (x, l) = y}.Finite := by
  obtain ⟨N, hN, hNU, hcpt⟩ := hZ.exists_mem_nhdsSet_forall_isCompact_setOf_mem hU hf hD
  refine ⟨N, hN, hNU, fun y l A hA ↦ ?_⟩
  have h : {x | (x, l) ∈ N ∧ f (x, l) = y} = {x | f (x, l) = y} ∩ {x | (x, l) ∈ N} := by
    ext x
    exact and_comm
  have hK := hcpt {y} isCompact_singleton l
  simp only [mem_singleton_iff, h] at hK ⊢
  exact finite_levelSet_inter_of_injective_of_isClosed_range hK (fun x hx ↦ (hA x hx.2 hx.1).1)
    (fun x hx ↦ (hA x hx.2 hx.1).2.1) fun x hx ↦ (hA x hx.2 hx.1).2.2

/-- **Small pieces of a regular level set.** Let `f` be strictly differentiable at `a`, with a
surjective Fredholm derivative whose kernel has dimension `n`. Then, for all small `r > 0`, the
part of the level set of `f` through `a` in the closed ball of radius `r` about `a` is compact, and
its part in the open ball is homeomorphic to an open subset of `𝕜ⁿ`. -/
theorem eventually_isCompact_and_exists_isOpenEmbedding_levelSet {f : E → F} {f' : E →L[𝕜] F}
    {a : E} (hf : HasStrictFDerivAt f f' a) (hf' : Surjective f') (hFred : f'.IsFredholm) {n : ℕ}
    (hn : Module.finrank 𝕜 f'.ker = n) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompact (closedBall a r ∩ {x | f x = f a}) ∧
      ∃ e : ↥(ball a r ∩ {x | f x = f a}) → (Fin n → 𝕜), IsOpenEmbedding e := by
  let φ := levelSetChartModel hf (LinearMap.range_eq_top.2 hf') hFred.closedComplemented_ker
    hFred.finite_ker hn rfl
  have ha : (⟨a, rfl⟩ : {x | f x = f a}) ∈ φ.source := mem_levelSetChartModel_source ..
  -- A compact neighbourhood of `a` in the level set, inside the domain of the chart.
  obtain ⟨N, hN, haN, hNφ⟩ := exists_compact_subset φ.open_target (φ.map_source ha)
  have hC : IsCompact (φ.symm '' N) := hN.image_of_continuousOn (φ.continuousOn_symm.mono hNφ)
  have haC : φ.symm '' N ∈ 𝓝 (⟨a, rfl⟩ : {x | f x = f a}) := by
    have := φ.symm.image_mem_nhds (φ.map_source ha) (mem_interior_iff_mem_nhds.1 haN)
    rwa [φ.left_inv ha] at this
  obtain ⟨ε, hε, hεC⟩ := Metric.mem_nhds_iff.1 haC
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  constructor
  · convert (hC.image continuous_subtypeVal).inter_left (isClosed_closedBall (x := a) (ε := r))
      using 1
    ext x
    refine and_congr_right fun hx ↦ ⟨fun hxa ↦ ⟨⟨x, hxa⟩, hεC ?_, rfl⟩, ?_⟩
    · exact mem_ball.2 ((mem_closedBall.1 hx).trans_lt hr.2)
    · rintro ⟨y, -, rfl⟩
      exact y.property
  · -- The open piece is an open subset of the domain of the chart.
    let i : ↥(ball a r ∩ {x | f x = f a}) → {x | f x = f a} := inclusion inter_subset_right
    have hsrc (x) : i x ∈ φ.source := by
      obtain ⟨y, hy, hyx⟩ := hεC (mem_ball.2 ((mem_ball.1 x.property.1).trans hr.2) :
        i x ∈ ball (⟨a, rfl⟩ : {x | f x = f a}) ε)
      exact hyx ▸ φ.map_target (hNφ hy)
    have hi : IsOpenEmbedding i := by
      refine .inclusion _ ?_
      convert (isOpen_ball (x := a) (ε := r)).preimage
        (continuous_subtypeVal (p := fun x ↦ f x = f a)) using 1
      exact ext fun x ↦ and_iff_left x.property
    exact ⟨_, φ.isOpenEmbedding_restrict.comp (.of_comp (fun x ↦ (⟨i x, hsrc x⟩ : φ.source))
      φ.open_source.isOpenEmbedding_subtypeVal hi)⟩

end TauCeti
