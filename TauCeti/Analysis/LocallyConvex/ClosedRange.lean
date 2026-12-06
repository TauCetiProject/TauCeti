/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.DoubleDual
public import TauCeti.Analysis.LocallyConvex.WeakDual.Annihilator
public import TauCeti.Analysis.LocallyConvex.WeakDual.BanachAlaoglu
public import TauCeti.Topology.Algebra.OpenMapping.Uniform
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.StrongTopology
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.Convex.AbsConvex
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.Normed.Module.Seminorm.Basic
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Topology.Algebra.Group.Baire
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Closed-range transposition for Fréchet spaces and strong-dual open mapping

Let `E` and `F` be Fréchet spaces over `𝕜` (`ℝ` or `ℂ`), and let `T : E →L[𝕜] F` be a continuous
linear map with strong transpose `T.precomp 𝕜 : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E`.

This file proves the Fréchet closed-range transposition theorem (Dieudonné–Schwartz, Komatsu):

* `ContinuousLinearMap.isClosed_range_iff_isClosed_map_toWeakDual_range_precomp`: `T` has closed
  range in `F` if and only if the range of `T.precomp 𝕜` is weak-star closed in `WeakDual 𝕜 E`.
  In the forward direction (`ContinuousLinearMap.range_precomp_eq_orthogonalBilin_ker`), the range
  of `T` is a closed subspace of `F`, hence a Fréchet space, so the complete uniform-group open
  mapping theorem makes `T` a quotient map onto its range and Hahn–Banach extends every functional
  annihilating `ker T`; hence `range (T.precomp 𝕜) = (ker T)⊥`. In the reverse direction, passing
  to the closure of `range T` reduces to dense range, where the Banach–Alaoglu theorem and a Baire
  category argument on the weak-star compact polar of a zero-neighbourhood recover the closure-step
  hypothesis of the open mapping theorem.
* `Submodule.isClosed_iff_isClosed_map_toWeakDual_of_surjective_applyₗ`: when canonical evaluation
  `E → StrongDual 𝕜 (StrongDual 𝕜 E)` is surjective (for instance, for a reflexive Fréchet space),
  a subspace of `StrongDual 𝕜 E` is strongly closed if and only if it is weak-star closed. Hence
  `ContinuousLinearMap.isClosed_range_iff_isClosed_range_precomp_of_surjective_applyₗ`: `T` has
  closed range if and only if `T.precomp 𝕜` has strongly closed range.
* `ContinuousLinearMap.equivOfBijectiveStrongDual`: a continuous linear bijection between strong
  duals of reflexive Fréchet spaces (in particular, DFS spaces) is a topological linear isomorphism,
  and hence an open map (`ContinuousLinearMap.isOpenMap_of_bijective_strongDual`).

## References

* J. Dieudonné and L. Schwartz, *La dualité dans les espaces `(F)` et `(LF)`*, Ann. Inst. Fourier
  **1** (1949), 61–101.
* H. Komatsu, *Projective and injective limits of weakly compact sequences of locally convex
  spaces*, J. Math. Soc. Japan **19** (1967), 366–383, Theorem 19.
* H. H. Schaefer, *Topological Vector Spaces*, Chapter IV, §7.
-/

public section

open Filter Set Topology
open scoped ComplexOrder Pointwise

namespace ContinuousLinearMap

section Forward

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [ContinuousSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F] [CompleteSpace F]
  [(𝓝 (0 : F)).IsCountablyGenerated] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [ContinuousSMul 𝕜 F]
  [LocallyConvexSpace ℝ F] [T2Space F]

/-- If a continuous linear map `T : E →L[𝕜] F` from a complete first-countable uniform
topological vector space into a Fréchet space has closed range, then the range of its transpose
`T.precomp 𝕜` is weak-star closed. -/
theorem isClosed_map_toWeakDual_range_precomp_of_isClosed_range (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range T.toLinearMap : Set F)) :
    IsClosed (((LinearMap.range (T.precomp 𝕜 : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).toLinearMap).map
      StrongDual.toWeakDual.toLinearMap : Submodule 𝕜 (WeakDual 𝕜 E)) : Set (WeakDual 𝕜 E)) := by
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 F := TauCeti.locallyConvexSpace_RCLike_iff.2 inferInstance
  have : PolynormableSpace 𝕜 F := LocallyConvexSpace.toPolynormableSpace
  rw [T.range_precomp_eq_orthogonalBilin_ker hT]
  exact Submodule.isClosed_map_orthogonalBilin_topDualPairing_flip _

end Forward

section BackwardHelpers

/-- Every element in `Set.range f` lies in `f '' WeakDual.polar 𝕜 (B m)` for some `m` along an
antitone neighbourhood basis `B` at zero. -/
private lemma exists_mem_image_polar_of_hasAntitoneBasis {𝕜 E M : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
    (f : WeakDual 𝕜 M →ₗ[𝕜] WeakDual 𝕜 E) {B : ℕ → Set M}
    (hB : (𝓝 (0 : M)).HasAntitoneBasis B) {a : WeakDual 𝕜 E} (ha : a ∈ Set.range f) :
    ∃ m, a ∈ f '' WeakDual.polar 𝕜 (B m) := by
  obtain ⟨ψ, rfl⟩ := ha
  have hψ : ψ ⁻¹' Metric.closedBall (0 : 𝕜) 1 ∈ 𝓝 (0 : M) :=
    (WeakDual.toStrongDual ψ).continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact Metric.closedBall_mem_nhds 0 one_pos)
  obtain ⟨m, hm⟩ := hB.mem_iff.1 hψ
  exact ⟨m, ψ, (WeakDual.polar_def 𝕜 (B m)).symm ▸ fun x hx ↦ by simpa using hm hx, rfl⟩

/-- Baire step on a compact subset `K ⊆ Set.range f` covered by images of weak-star polars along
an antitone neighbourhood basis `B`: some `f '' WeakDual.polar 𝕜 (B n₀)` contains `K ∩ (φ₀ +ᵥ W)`
for an open balanced zero-neighbourhood `W`. -/
private lemma exists_inter_vadd_subset_image_polar {𝕜 E M : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul 𝕜 M]
    (f : WeakDual 𝕜 M →ₗ[𝕜] WeakDual 𝕜 E) (hf_cont : Continuous f)
    {K : Set (WeakDual 𝕜 E)} (hKc : IsCompact K) (h0K : (0 : WeakDual 𝕜 E) ∈ K)
    (hKsub : K ⊆ Set.range f) {B : ℕ → Set M} (hB : (𝓝 (0 : M)).HasAntitoneBasis B) :
    ∃ n₀ : ℕ, ∃ φ₀ ∈ K, ∃ W : Set (WeakDual 𝕜 E),
      W ∈ 𝓝 (0 : WeakDual 𝕜 E) ∧ IsOpen W ∧ Balanced 𝕜 W ∧
      K ∩ (φ₀ +ᵥ W) ⊆ f '' WeakDual.polar 𝕜 (B n₀) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have : Nonempty K := ⟨⟨0, h0K⟩⟩
  let F : ℕ → Set K := fun n ↦ ((↑) : K → WeakDual 𝕜 E) ⁻¹' (f '' WeakDual.polar 𝕜 (B n))
  have hF_closed : ∀ n, IsClosed (F n) := fun n ↦
    ((WeakDual.isCompact_polar_of_mem_nhds (hB.mem n)).image hf_cont).isClosed.preimage
      continuous_subtypeVal
  have hF_cover : ⋃ n, F n = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun ⟨φ, hφ⟩ ↦ Set.mem_iUnion.2 ?_
    exact exists_mem_image_polar_of_hasAntitoneBasis f hB (hKsub hφ)
  obtain ⟨n₀, φ₀', hφ₀'⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
  have hmem : F n₀ ∈ 𝓝 φ₀' := mem_interior_iff_mem_nhds.1 hφ₀'
  rw [nhds_subtype] at hmem
  obtain ⟨V, hV, hVK⟩ := Filter.mem_comap.1 hmem
  -- Pull `V` back along `x ↦ φ₀'.val + x` so zero maps into `V`, and shrink to open balanced `W`.
  have hV0 : (fun x : WeakDual 𝕜 E ↦ φ₀'.val + x) ⁻¹' V ∈ 𝓝 (0 : WeakDual 𝕜 E) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨W, ⟨hWm, hWo, hWb⟩, hWV⟩ :=
    (nhds_basis_open_balanced 𝕜 (WeakDual 𝕜 E)).mem_iff.1 hV0
  refine ⟨n₀, φ₀'.val, φ₀'.property, W, hWm, hWo, hWb, fun φ ⟨hφK, x, hxW, hxφ⟩ ↦ ?_⟩
  refine hVK (a := ⟨φ, hφK⟩) ?_
  have hxV : φ₀'.val + x ∈ V := hWV hxW
  simpa [← hxφ, vadd_eq_add] using hxV

/-- Baire step combined with neighbourhood shrinking yields an open balanced `W₁` and `t > 0`
such that `K ∩ W₁ ⊆ ((2 / t : ℝ) : 𝕜) • (f '' WeakDual.polar 𝕜 (B n₀))`. -/
private lemma exists_nhds_inter_subset_smul_image_polar {𝕜 E M : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul 𝕜 M]
    (f : WeakDual 𝕜 M →ₗ[𝕜] WeakDual 𝕜 E) (hf_cont : Continuous f)
    {U₀ : Set E} (hU₀ : U₀ ∈ 𝓝 (0 : E)) {R : Submodule 𝕜 (WeakDual 𝕜 E)}
    (hR : IsClosed (R : Set (WeakDual 𝕜 E))) (hRf : (R : Set (WeakDual 𝕜 E)) ⊆ Set.range f)
    {B : ℕ → Set M} (hB : (𝓝 (0 : M)).HasAntitoneBasis B) :
    ∃ t : ℝ, 0 < t ∧ ∃ n₀ : ℕ, ∃ W₁ : Set (WeakDual 𝕜 E),
      W₁ ∈ 𝓝 (0 : WeakDual 𝕜 E) ∧ IsOpen W₁ ∧ Balanced 𝕜 W₁ ∧
      (WeakDual.polar 𝕜 U₀ ∩ (R : Set (WeakDual 𝕜 E))) ∩ W₁ ⊆
        ((2 / t : ℝ) : 𝕜) • (f '' WeakDual.polar 𝕜 (B n₀)) := by
  let K : Set (WeakDual 𝕜 E) := WeakDual.polar 𝕜 U₀ ∩ (R : Set (WeakDual 𝕜 E))
  have hKc : IsCompact K := (WeakDual.isCompact_polar_of_mem_nhds hU₀).inter_right hR
  have h0K : (0 : WeakDual 𝕜 E) ∈ K :=
    ⟨(WeakDual.polar_def 𝕜 U₀).symm ▸ fun _ _ ↦ by simp, R.zero_mem⟩
  have hpolar : AbsConvex 𝕜 (WeakDual.polar 𝕜 U₀) := (topDualPairing 𝕜 E).flip.polar_AbsConvex U₀
  have hpconv : Convex ℝ (WeakDual.polar 𝕜 U₀) :=
    (convex_RCLike_iff_convex_real (K := 𝕜) (E := WeakDual 𝕜 E)).1 hpolar.2
  have hKconv : Convex ℝ K := hpconv.inter (R.restrictScalars ℝ).convex
  obtain ⟨n₀, φ₀, hφ₀, W, hWm, hWo, -, hsub⟩ :=
    exists_inter_vadd_subset_image_polar f hf_cont hKc h0K (Set.inter_subset_right.trans hRf) hB
  obtain ⟨W₀, hW₀o, hW₀m, hW₀add⟩ :=
    exists_open_nhds_zero_add_subset (hWo.mem_nhds (mem_of_mem_nhds hWm))
  obtain ⟨W₁, ⟨hW₁m, hW₁o, hW₁b⟩, hW₁sub⟩ :=
    (nhds_basis_open_balanced 𝕜 (WeakDual 𝕜 E)).mem_iff.1 (hW₀o.mem_nhds hW₀m)
  dsimp only [id_eq] at hW₁sub
  have hsmul0 : Tendsto (fun t : ℝ ↦ (t : 𝕜) • (-φ₀)) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ (t : 𝕜) • (-φ₀)) :=
      Continuous.smul (M := 𝕜) RCLike.continuous_ofReal continuous_const
    exact hcont.continuousAt.tendsto.trans_eq (by rw [RCLike.ofReal_zero, zero_smul])
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.1 (hsmul0 hW₁m)
  let t : ℝ := min 1 (δ / 2)
  have ht0 : 0 < t := lt_min one_pos (half_pos hδ0)
  have htφ₀ : (t : 𝕜) • (-φ₀) ∈ W₁ := by
    refine hδ ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ0)
  have hA : AbsConvex 𝕜 (WeakDual.polar 𝕜 (B n₀)) :=
    (topDualPairing 𝕜 M).flip.polar_AbsConvex (B n₀)
  have hAc : Convex ℝ (f '' WeakDual.polar 𝕜 (B n₀)) :=
    (convex_RCLike_iff_convex_real (K := 𝕜) (E := WeakDual 𝕜 E)).1 (hA.2.linear_image f)
  have hAb : Balanced 𝕜 (f '' WeakDual.polar 𝕜 (B n₀)) := hA.1.image f
  have hadd : W₁ + W₁ ⊆ W := (Set.add_subset_add hW₁sub hW₁sub).trans hW₀add
  have ht1 : t ≤ 1 := min_le_left _ _
  -- Pass the weak dual module structures explicitly to avoid unfolding its type synonym.
  have hstep : K ∩ W₁ ⊆ ((2 / t : ℝ) : 𝕜) • (f '' WeakDual.polar 𝕜 (B n₀)) :=
    @TauCeti.subset_smul_of_inter_vadd_subset 𝕜 (WeakDual 𝕜 E) _
      inferInstance WeakDual.instModule (WeakDual.instModule' ℝ) WeakDual.instIsScalarTower
      K _ W W₁ φ₀ hKconv hφ₀ hAb hAc hW₁b hadd hsub t ht0 ht1 htφ₀
  exact ⟨t, ht0, n₀, W₁, hW₁m, hW₁o, hW₁b, hstep⟩

/-- Combining the Baire step with compactness of `K` yields a uniform scalar multiple of a single
`f '' WeakDual.polar 𝕜 (B N)` containing `K`. -/
private lemma exists_subset_smul_image_polar {𝕜 E M : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul 𝕜 M]
    (f : WeakDual 𝕜 M →ₗ[𝕜] WeakDual 𝕜 E) (hf_cont : Continuous f)
    {U₀ : Set E} (hU₀ : U₀ ∈ 𝓝 (0 : E)) {R : Submodule 𝕜 (WeakDual 𝕜 E)}
    (hR : IsClosed (R : Set (WeakDual 𝕜 E))) (hRf : (R : Set (WeakDual 𝕜 E)) ⊆ Set.range f)
    {B : ℕ → Set M} (hB : (𝓝 (0 : M)).HasAntitoneBasis B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
      WeakDual.polar 𝕜 U₀ ∩ (R : Set (WeakDual 𝕜 E)) ⊆
        ((C : ℝ) : 𝕜) • (f '' WeakDual.polar 𝕜 (B N)) := by
  let K : Set (WeakDual 𝕜 E) := WeakDual.polar 𝕜 U₀ ∩ (R : Set (WeakDual 𝕜 E))
  have hKc : IsCompact K := (WeakDual.isCompact_polar_of_mem_nhds hU₀).inter_right hR
  have hpolar : AbsConvex 𝕜 (WeakDual.polar 𝕜 U₀) := (topDualPairing 𝕜 E).flip.polar_AbsConvex U₀
  have hKb : Balanced 𝕜 K := hpolar.1.inter fun c _ _ ⟨φ, hφ, hy⟩ ↦ hy ▸ R.smul_mem c hφ
  have hpconv : Convex ℝ (WeakDual.polar 𝕜 U₀) :=
    (convex_RCLike_iff_convex_real (K := 𝕜) (E := WeakDual 𝕜 E)).1 hpolar.2
  have hKconv : Convex ℝ K := hpconv.inter (R.restrictScalars ℝ).convex
  obtain ⟨t, ht0, n₀, W₁, hW₁m, hW₁o, hW₁b, hKW₁⟩ :=
    exists_nhds_inter_subset_smul_image_polar f hf_cont hU₀ hR hRf hB
  obtain ⟨s, hsK, hs⟩ := hKc.elim_nhds_subcover (fun a ↦ a +ᵥ W₁) fun a _ ↦
    (hW₁o.vadd a).mem_nhds (by simpa [Set.mem_vadd_set] using mem_of_mem_nhds hW₁m)
  classical
  let mFun : WeakDual 𝕜 E → ℕ := fun a ↦
    if ha : a ∈ K then (exists_mem_image_polar_of_hasAntitoneBasis f hB (hRf ha.2)).choose else 0
  let N := max n₀ (s.sup mFun)
  let A' := f '' WeakDual.polar 𝕜 (B N)
  have hBmono : ∀ k ≤ N, f '' WeakDual.polar 𝕜 (B k) ⊆ A' := fun k hk ↦
    Set.image_mono fun ψ hψ x hx ↦ hψ x (hB.antitone hk hx)
  let C : ℝ := 1 + 4 / t
  refine ⟨C, by dsimp [C]; positivity, N, fun φ hφK ↦ ?_⟩
  obtain ⟨a, has, haW₁⟩ := Set.mem_iUnion₂.1 (hs hφK)
  have hdiffW₁ : φ - a ∈ W₁ := by obtain ⟨w, hw, hwa⟩ := haW₁; simpa [← hwa, vadd_eq_add] using hw
  have hconv := hKconv hφK (hKb.neg_mem_iff.2 (hsK a has))
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have hmidKW₁ : (2⁻¹ : ℝ) • (φ - a) ∈ K ∩ W₁ :=
    ⟨by simpa only [sub_eq_add_neg, smul_add] using hconv, by
      simpa only [WeakDual.real_smul_eq_coe_smul] using
        hW₁b ((2⁻¹ : ℝ) : 𝕜) (by norm_num) ⟨φ - a, hdiffW₁, rfl⟩⟩
  obtain ⟨u, huA, hu⟩ := hKW₁ hmidKW₁
  have hdiffA' : φ - a ∈ (4 / t : ℝ) • A' := by
    refine ⟨u, hBmono n₀ (le_max_left _ _) huA, ?_⟩
    have hu' : (2 / t : ℝ) • u = (2⁻¹ : ℝ) • (φ - a) :=
      (WeakDual.real_smul_eq_coe_smul _ _).trans hu
    dsimp only
    rw [show (4 / t : ℝ) = 2 * (2 / t) by ring, ← smul_smul, hu', smul_smul]
    norm_num
  have haA' : a ∈ A' := hBmono (mFun a) ((Finset.le_sup has).trans (le_max_right _ _)) (by
    simp only [mFun, dite_eq_left (hsK a has)]
    exact (exists_mem_image_polar_of_hasAntitoneBasis f hB (hRf (hsK a has).2)).choose_spec)
  have hAb : AbsConvex 𝕜 (WeakDual.polar 𝕜 (B N)) := (topDualPairing 𝕜 M).flip.polar_AbsConvex (B N)
  have hAc : Convex ℝ A' :=
    (convex_RCLike_iff_convex_real (K := 𝕜) (E := WeakDual 𝕜 E)).1 (hAb.2.linear_image f)
  let : Module ℝ (WeakDual 𝕜 E) := WeakDual.instModule' ℝ
  have ha₁ : a ∈ (1 : ℝ) • A' := ⟨a, haA', one_smul ℝ a⟩
  have hEq : C • A' = (1 : ℝ) • A' + (4 / t : ℝ) • A' :=
    Convex.add_smul (𝕜 := ℝ) (E := WeakDual 𝕜 E) hAc zero_le_one (by positivity)
  have hsum : φ ∈ C • A' := hEq.symm ▸ (by
    simpa only [add_sub_cancel] using Set.add_mem_add ha₁ hdiffA')
  obtain ⟨v, hv, heq⟩ := hsum
  exact ⟨v, hv, (WeakDual.real_smul_eq_coe_smul _ _).symm.trans heq⟩

/-- For a continuous linear map `T₀ : E →L[𝕜] M` between locally convex spaces over `𝕜` whose
transpose `T₀.precomp 𝕜` is injective with weak-star closed range, and `M` is first countable, the
closure of `T₀ '' U` is a zero-neighbourhood in `M` for every zero-neighbourhood `U` in `E`. -/
private lemma closure_image_mem_nhds_zero_of_isClosed_map_toWeakDual_range_precomp
    {𝕜 E M : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
    [AddCommGroup M] [Module 𝕜 M] [Module ℝ M] [IsScalarTower ℝ 𝕜 M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul 𝕜 M] [LocallyConvexSpace ℝ M]
    [(𝓝 (0 : M)).IsCountablyGenerated] (T₀ : E →L[𝕜] M)
    (hT₀_inj : Function.Injective (T₀.precomp 𝕜 : StrongDual 𝕜 M →L[𝕜] StrongDual 𝕜 E))
    (hR : IsClosed (((LinearMap.range
      (T₀.precomp 𝕜 : StrongDual 𝕜 M →L[𝕜] StrongDual 𝕜 E).toLinearMap).map
      StrongDual.toWeakDual.toLinearMap : Submodule 𝕜 (WeakDual 𝕜 E)) : Set (WeakDual 𝕜 E)))
    {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    closure ((T₀ : E → M) '' U) ∈ 𝓝 (0 : M) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.2 inferInstance
  have : PolynormableSpace 𝕜 E := LocallyConvexSpace.toPolynormableSpace
  obtain ⟨p, hp_cont, hpU⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.1 hU
  let U₀ : Set E := Seminorm.ball p 0 1
  have hU₀m : U₀ ∈ 𝓝 (0 : E) := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_of_mem hp_cont
  have hU₀abs : AbsConvex 𝕜 U₀ := p.absConvex_ball_zero 1
  obtain ⟨B, hB⟩ := (𝓝 (0 : M)).exists_antitone_basis
  let R : Submodule 𝕜 (WeakDual 𝕜 E) :=
    (LinearMap.range (T₀.precomp 𝕜 : StrongDual 𝕜 M →L[𝕜] StrongDual 𝕜 E).toLinearMap).map
      StrongDual.toWeakDual.toLinearMap
  let f : WeakDual 𝕜 M →ₗ[𝕜] WeakDual 𝕜 E :=
    { toFun := fun ψ ↦ StrongDual.toWeakDual ((WeakDual.toStrongDual ψ).comp T₀)
      map_add' := fun ψ₁ ψ₂ ↦ DFunLike.ext _ _ fun _ ↦ rfl
      map_smul' := fun c ψ ↦ DFunLike.ext _ _ fun _ ↦ rfl }
  have hRf : (R : Set (WeakDual 𝕜 E)) ⊆ Set.range f := by
    rintro _ ⟨_, ⟨ψ, rfl⟩, rfl⟩; exact ⟨StrongDual.toWeakDual ψ, rfl⟩
  obtain ⟨C, hC, N, hKsub⟩ :=
    exists_subset_smul_image_polar f (WeakDual.continuous_precomp T₀) hU₀m hR hRf hB
  have hpol : StrongDual.polar 𝕜 ((T₀ : E → M) '' U₀) ⊆
      StrongDual.polar 𝕜 (((C⁻¹ : ℝ) : 𝕜) • B N) := fun ψ hψ ↦ by
    have hψ_comp : StrongDual.toWeakDual (T₀.precomp 𝕜 ψ) ∈ WeakDual.polar 𝕜 U₀ ∩ (R : Set _) :=
      ⟨(WeakDual.polar_def 𝕜 U₀).symm ▸ fun x hx ↦ (StrongDual.mem_polar_iff 𝕜 _).1 hψ (T₀ x)
        ⟨x, hx, rfl⟩, ⟨T₀.precomp 𝕜 ψ, ⟨ψ, rfl⟩, rfl⟩⟩
    obtain ⟨_, ⟨ψ₁, hψ₁, rfl⟩, hCeq⟩ := hKsub hψ_comp
    have hψ_eq : ψ = ((C : ℝ) : 𝕜) • WeakDual.toStrongDual ψ₁ := hT₀_inj (by
      ext x
      simpa [f, WeakDual.real_smul_apply, RCLike.real_smul_eq_coe_mul] using
        congrArg (fun φ : WeakDual 𝕜 E ↦ φ x) hCeq.symm)
    rw [hψ_eq, StrongDual.mem_polar_iff]
    rintro _ ⟨z, hz, rfl⟩
    have hψ₁z : ‖ψ₁ z‖ ≤ 1 := by rw [WeakDual.polar_def] at hψ₁; exact hψ₁ z hz
    calc ‖(((C : ℝ) : 𝕜) • WeakDual.toStrongDual ψ₁) (((C⁻¹ : ℝ) : 𝕜) • z)‖
        = C * C⁻¹ * ‖ψ₁ z‖ := by
          simp only [smul_apply, map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
            abs_of_pos hC, abs_of_pos (inv_pos.2 hC), WeakDual.toStrongDual_apply]
          ring
      _ ≤ 1 := by rw [mul_inv_cancel₀ hC.ne', one_mul]; exact hψ₁z
  have hT₀_abs : AbsConvex 𝕜 ((T₀ : E → M) '' U₀) :=
    ⟨hU₀abs.1.image T₀.toLinearMap, hU₀abs.2.linear_image T₀.toLinearMap⟩
  have hbip := hT₀_abs.bipolar_eq_closure ⟨0, 0, by simp [U₀], map_zero T₀⟩
  have hsmul_sub : ((C⁻¹ : ℝ) : 𝕜) • B N ⊆ closure ((T₀ : E → M) '' U) := by
    refine Subset.trans ?_ (closure_mono (Set.image_mono hpU))
    rw [← hbip]; intro y hy ψ hψ; exact (StrongDual.mem_polar_iff 𝕜 _).1 (hpol hψ) y hy
  exact Filter.mem_of_superset ((set_smul_mem_nhds_zero_iff (by positivity)).2 (hB.mem N)) hsmul_sub

end BackwardHelpers

section Backward

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
  [(𝓝 (0 : F)).IsCountablyGenerated] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [ContinuousSMul 𝕜 F]
  [LocallyConvexSpace ℝ F] [T2Space F]

/-- If a continuous linear map from a Fréchet space into a Hausdorff first-countable locally
convex space has transpose with weak-star closed range, then the map has closed range. -/
theorem isClosed_range_of_isClosed_map_toWeakDual_range_precomp (T : E →L[𝕜] F)
    (hR : IsClosed (((LinearMap.range
      (T.precomp 𝕜 : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).toLinearMap).map
      StrongDual.toWeakDual.toLinearMap : Submodule 𝕜 (WeakDual 𝕜 E)) : Set (WeakDual 𝕜 E))) :
    IsClosed (LinearMap.range T.toLinearMap : Set F) := by
  let M : Submodule 𝕜 F := (LinearMap.range T.toLinearMap).topologicalClosure
  have hM_closed : IsClosed (M : Set F) :=
    (LinearMap.range T.toLinearMap).isClosed_topologicalClosure
  have : (𝓝 (0 : M)).IsCountablyGenerated := by
    rw [nhds_induced]; exact Filter.comap.isCountablyGenerated _ _
  let T₀ : E →L[𝕜] M := T.codRestrict M fun x ↦ Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  have hT₀_inj := injective_precomp_of_denseRange T.denseRange_codRestrict_topologicalClosure
  have hT₀_range :
      LinearMap.range (T₀.precomp 𝕜 : StrongDual 𝕜 M →L[𝕜] StrongDual 𝕜 E).toLinearMap =
      LinearMap.range (T.precomp 𝕜 : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).toLinearMap := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨ψ, rfl⟩
      have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
      have : LocallyConvexSpace 𝕜 F := TauCeti.locallyConvexSpace_RCLike_iff.2 inferInstance
      have : PolynormableSpace 𝕜 F := LocallyConvexSpace.toPolynormableSpace
      obtain ⟨ψ', hψ'⟩ := StrongDual.exists_extension M ψ
      exact ⟨ψ', ContinuousLinearMap.ext fun x ↦ hψ' (T₀ x)⟩
    · rintro _ ⟨ψ, rfl⟩
      exact ⟨ψ.comp M.subtypeL, ContinuousLinearMap.ext fun x ↦ rfl⟩
  let R : Submodule 𝕜 (WeakDual 𝕜 E) :=
    (LinearMap.range (T₀.precomp 𝕜 : StrongDual 𝕜 M →L[𝕜] StrongDual 𝕜 E).toLinearMap).map
      StrongDual.toWeakDual.toLinearMap
  have hR_closed : IsClosed (R : Set (WeakDual 𝕜 E)) := by simpa [R, hT₀_range] using hR
  have : LocallyConvexSpace ℝ M :=
    IsInducing.locallyConvexSpace (f := (M.restrictScalars ℝ).subtype) .subtypeVal
  have hT₀_nhds : ∀ U ∈ 𝓝 (0 : E), closure ((T₀ : E → M) '' U) ∈ 𝓝 (0 : M) :=
    fun _ hU ↦
      closure_image_mem_nhds_zero_of_isClosed_map_toWeakDual_range_precomp T₀ hT₀_inj hR_closed hU
  have hT₀_open : IsOpenMap T₀ :=
    TauCeti.isOpenMap_of_closure_image_mem_nhds_of_complete T₀ T₀.continuous.continuousAt hT₀_nhds
  have hT₀_top : LinearMap.range T₀.toLinearMap = ⊤ := by
    refine (LinearMap.range T₀.toLinearMap).eq_top_of_nonempty_interior' ?_
    exact (hT₀_open.isOpen_range).interior_eq.symm ▸ ⟨0, 0, map_zero T₀⟩
  have hT_eq : (LinearMap.range T.toLinearMap : Set F) = (M : Set F) := by
    refine Subset.antisymm (Submodule.le_topologicalClosure _) fun y hy ↦ ?_
    have hy' : (⟨y, hy⟩ : M) ∈ LinearMap.range T₀.toLinearMap := hT₀_top.symm ▸ Submodule.mem_top
    obtain ⟨x, hx⟩ := hy'
    exact ⟨x, congrArg Subtype.val hx⟩
  exact hT_eq.symm ▸ hM_closed

variable [CompleteSpace F]

/-- **Closed-range transposition for Fréchet spaces.** A continuous linear map `T : E →L[𝕜] F`
between Fréchet spaces has closed range if and only if the range of its transpose `T.precomp 𝕜`
is weak-star closed in `WeakDual 𝕜 E`. -/
theorem isClosed_range_iff_isClosed_map_toWeakDual_range_precomp (T : E →L[𝕜] F) :
    IsClosed (LinearMap.range T.toLinearMap : Set F) ↔
      IsClosed (((LinearMap.range
        (T.precomp 𝕜 : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).toLinearMap).map
        StrongDual.toWeakDual.toLinearMap : Submodule 𝕜 (WeakDual 𝕜 E)) : Set (WeakDual 𝕜 E)) :=
  ⟨T.isClosed_map_toWeakDual_range_precomp_of_isClosed_range,
    T.isClosed_range_of_isClosed_map_toWeakDual_range_precomp⟩

/-- **Closed-range transposition for reflexive Fréchet spaces.** If canonical evaluation
`E → StrongDual 𝕜 (StrongDual 𝕜 E)` is surjective, then a continuous linear map `T : E →L[𝕜] F`
between Fréchet spaces has closed range if and only if its transpose `T.precomp 𝕜` has strongly
closed range. -/
theorem isClosed_range_iff_isClosed_range_precomp_of_surjective_applyₗ
    (hsurj : Function.Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E → StrongDual 𝕜 (StrongDual 𝕜 E)))
    (T : E →L[𝕜] F) :
    IsClosed (LinearMap.range T.toLinearMap : Set F) ↔
      IsClosed (LinearMap.range (T.precomp 𝕜 : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).toLinearMap :
        Set (StrongDual 𝕜 E)) :=
  T.isClosed_range_iff_isClosed_map_toWeakDual_range_precomp.trans
    (Submodule.isClosed_iff_isClosed_map_toWeakDual_of_surjective_applyₗ hsurj _).symm

end Backward

section StrongDualOpenMapping

variable {𝕜 F₁ F₂ : Type*} [RCLike 𝕜]

variable [AddCommGroup F₁] [Module 𝕜 F₁] [UniformSpace F₁] [IsUniformAddGroup F₁] [CompleteSpace F₁]
  [(𝓝 (0 : F₁)).IsCountablyGenerated] [Module ℝ F₁] [IsScalarTower ℝ 𝕜 F₁] [ContinuousSMul 𝕜 F₁]
  [LocallyConvexSpace ℝ F₁] [T2Space F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [UniformSpace F₂] [IsUniformAddGroup F₂] [CompleteSpace F₂]
  [(𝓝 (0 : F₂)).IsCountablyGenerated] [Module ℝ F₂] [IsScalarTower ℝ 𝕜 F₂] [ContinuousSMul 𝕜 F₂]
  [LocallyConvexSpace ℝ F₂] [T2Space F₂]

/-- **Open mapping theorem for strong duals of reflexive Fréchet spaces (in particular DFS
spaces).** A continuous linear bijection between strong duals of reflexive Fréchet spaces is a
topological linear isomorphism. -/
noncomputable def equivOfBijectiveStrongDual
    (h₁ : Function.Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      F₁ → StrongDual 𝕜 (StrongDual 𝕜 F₁)))
    (h₂ : Function.Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      F₂ → StrongDual 𝕜 (StrongDual 𝕜 F₂)))
    (T : StrongDual 𝕜 F₁ →L[𝕜] StrongDual 𝕜 F₂) (hT : Function.Bijective T) :
    StrongDual 𝕜 F₁ ≃L[𝕜] StrongDual 𝕜 F₂ := by
  have : BaireSpace F₁ := TauCeti.baireSpace_of_complete_isUniformAddGroup
  have : BaireSpace F₂ := TauCeti.baireSpace_of_complete_isUniformAddGroup
  have : ContinuousSMul ℝ F₁ := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 F₁ := TauCeti.locallyConvexSpace_RCLike_iff.2 inferInstance
  have : PolynormableSpace 𝕜 F₁ := LocallyConvexSpace.toPolynormableSpace
  have := TauCeti.NormedRing.IsTate.of_nontriviallyNormedField 𝕜
  let S : F₂ →L[𝕜] F₁ := T.predualOfSurjectiveApplyₗ h₁ h₂
  have hST : S.precomp 𝕜 = T := precomp_predualOfSurjectiveApplyₗ h₁ h₂ T
  have hTclosed : IsClosed (LinearMap.range T.toLinearMap : Set (StrongDual 𝕜 F₂)) := by
    rw [LinearMap.range_eq_top.2 hT.surjective]
    exact isClosed_univ
  have hSclosed : IsClosed (LinearMap.range S.toLinearMap : Set F₁) :=
    (S.isClosed_range_iff_isClosed_range_precomp_of_surjective_applyₗ h₂).2
      (by simpa [hST] using hTclosed)
  have hS_surj : Function.Surjective S := by
    have hbot : (LinearMap.range S.toLinearMap).orthogonalBilin (topDualPairing 𝕜 F₁).flip = ⊥ := by
      refine eq_bot_iff.2 fun φ hφ ↦ hT.injective ?_
      rw [← hST, map_zero]
      exact ContinuousLinearMap.ext fun y ↦ hφ (S y) ⟨y, rfl⟩
    have hcl := Submodule.orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure
      (LinearMap.range S.toLinearMap)
    rw [hbot, Submodule.orthogonalBilin_bot, hSclosed.submodule_topologicalClosure_eq] at hcl
    exact LinearMap.range_eq_top.1 hcl.symm
  have hS_inj : Function.Injective S := (injective_iff_map_eq_zero _).2 fun y hy ↦ by
    have : SeparatingDual 𝕜 F₂ := TauCeti.instSeparatingDualOfLocallyConvexSpace
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun ψ ↦ ?_
    obtain ⟨φ, rfl⟩ := hT.surjective ψ
    rw [← hST, precomp_apply, comp_apply, hy, map_zero]
  have hS_quot : IsQuotientMap S :=
    TauCeti.HasZeroSequenceOfUnits.isQuotientMap_of_complete S hS_surj S.continuous.continuousAt
      fun x ↦ (continuous_smul.comp (continuous_id.prodMk continuous_const)).continuousAt
  let eS : F₂ ≃L[𝕜] F₁ := ContinuousLinearEquiv.ofIsHomeomorph
    (LinearEquiv.ofBijective S.toLinearMap ⟨hS_inj, hS_surj⟩)
    (isHomeomorph_iff_isQuotientMap_injective.2 ⟨hS_quot, hS_inj⟩)
  -- Both equivalence constructors take their forward map from `S`.
  have heS (y : F₂) : eS y = S y := rfl
  refine ContinuousLinearEquiv.ofContinuousLinearMap T (eS.symm.toContinuousLinearMap.precomp 𝕜)
    ?_ ?_
  · ext ψ y
    rw [comp_apply, precomp_apply, ← hST, precomp_apply]
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe, ← heS, eS.symm_apply_apply, id_apply]
  · ext φ x
    rw [comp_apply, ← hST, precomp_apply, precomp_apply]
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe, ← heS, eS.apply_symm_apply, id_apply]

@[simp]
theorem coe_equivOfBijectiveStrongDual
    (h₁ : Function.Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      F₁ → StrongDual 𝕜 (StrongDual 𝕜 F₁)))
    (h₂ : Function.Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      F₂ → StrongDual 𝕜 (StrongDual 𝕜 F₂)))
    (T : StrongDual 𝕜 F₁ →L[𝕜] StrongDual 𝕜 F₂) (hT : Function.Bijective T) :
    ⇑(equivOfBijectiveStrongDual h₁ h₂ T hT) = T := by
  simp [equivOfBijectiveStrongDual]

/-- A continuous linear bijection between strong duals of reflexive Fréchet spaces is an open
map. -/
theorem isOpenMap_of_bijective_strongDual
    (h₁ : Function.Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      F₁ → StrongDual 𝕜 (StrongDual 𝕜 F₁)))
    (h₂ : Function.Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      F₂ → StrongDual 𝕜 (StrongDual 𝕜 F₂)))
    (T : StrongDual 𝕜 F₁ →L[𝕜] StrongDual 𝕜 F₂) (hT : Function.Bijective T) :
    IsOpenMap T := by
  rw [← coe_equivOfBijectiveStrongDual h₁ h₂ T hT]
  exact (equivOfBijectiveStrongDual h₁ h₂ T hT).toHomeomorph.isOpenMap

end StrongDualOpenMapping

end ContinuousLinearMap
