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
import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.StrongTopology
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer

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

section ReflexiveDualClosed

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [ContinuousSMul 𝕜 E]

/-- In the dual of a topological vector space whose canonical evaluation into the strong bidual is
surjective, a subspace is strongly closed if and only if it is weak-star closed. -/
theorem Submodule.isClosed_iff_isClosed_map_toWeakDual_of_surjective_applyₗ
    (hsurj : Function.Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E → StrongDual 𝕜 (StrongDual 𝕜 E)))
    (S : Submodule 𝕜 (StrongDual 𝕜 E)) :
    IsClosed (S : Set (StrongDual 𝕜 E)) ↔
      IsClosed (S.map StrongDual.toWeakDual.toLinearMap : Set (WeakDual 𝕜 E)) := by
  constructor
  · intro hS
    have : ContinuousSMul ℝ (StrongDual 𝕜 E) := IsScalarTower.continuousSMul 𝕜
    have : LocallyConvexSpace 𝕜 (StrongDual 𝕜 E) :=
      TauCeti.locallyConvexSpace_RCLike_iff.2 inferInstance
    have : PolynormableSpace 𝕜 (StrongDual 𝕜 E) := LocallyConvexSpace.toPolynormableSpace
    let M : Submodule 𝕜 E := S.orthogonalBilin (topDualPairing 𝕜 E)
    have hcl := S.orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure
    rw [hS.submodule_topologicalClosure_eq] at hcl
    have hSM : S = M.orthogonalBilin (topDualPairing 𝕜 E).flip := by
      refine le_antisymm (fun φ hφ x hx ↦ hx φ hφ) fun φ hφ ↦ ?_
      rw [← hcl]
      intro Φ hΦ
      obtain ⟨x, rfl⟩ := hsurj Φ
      exact hφ x fun ψ hψ ↦ hΦ ψ hψ
    rw [hSM]
    exact Submodule.isClosed_map_orthogonalBilin_topDualPairing_flip M
  · intro hW
    have hpre : StrongDual.toWeakDual ⁻¹'
        (S.map StrongDual.toWeakDual.toLinearMap : Set (WeakDual 𝕜 E)) = (S : Set _) := by
      ext φ
      simp [StrongDual.toWeakDual.injective.eq_iff]
    rw [← hpre]
    exact hW.preimage WeakDual.continuous_toWeakDual

end ReflexiveDualClosed

namespace ContinuousLinearMap

section Forward

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [ContinuousSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F] [CompleteSpace F]
  [(𝓝 (0 : F)).IsCountablyGenerated] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [ContinuousSMul 𝕜 F]
  [LocallyConvexSpace ℝ F] [T2Space F]

/-- If a continuous linear map `T : E →L[𝕜] F` into a Fréchet space has closed range, then the
range of its transpose `T.precomp 𝕜` is the annihilator of `ker T`. -/
theorem range_precomp_eq_orthogonalBilin_ker (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range T.toLinearMap : Set F)) :
    LinearMap.range (T.precomp 𝕜 : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).toLinearMap =
      (LinearMap.ker T.toLinearMap).orthogonalBilin (topDualPairing 𝕜 E).flip := by
  refine le_antisymm ?_ fun φ hφ ↦ ?_
  · rintro _ ⟨ψ, rfl⟩ x hx
    change ψ (T.toLinearMap x) = 0
    rw [LinearMap.mem_ker.1 hx, map_zero]
  · let M := LinearMap.range T.toLinearMap
    have : CompleteSpace M := hT.completeSpace_coe
    have : IsUniformAddGroup M :=
      isUniformEmbedding_subtypeVal.isUniformInducing.isUniformAddGroup M.subtype
    have : (𝓝 (0 : M)).IsCountablyGenerated := by
      rw [nhds_induced]
      exact Filter.comap.isCountablyGenerated _ _
    have : BaireSpace M := TauCeti.baireSpace_of_complete_isUniformAddGroup
    have := TauCeti.NormedRing.IsTate.of_nontriviallyNormedField 𝕜
    let T₀ : E →L[𝕜] M := T.codRestrict M fun x ↦ ⟨x, rfl⟩
    have hT₀_surj : Function.Surjective T₀ := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
    have hT₀_quot : IsQuotientMap T₀ :=
      TauCeti.HasZeroSequenceOfUnits.isQuotientMap_of_complete T₀ hT₀_surj
        T₀.continuous.continuousAt fun x ↦
          (continuous_smul.comp (continuous_id.prodMk continuous_const)).continuousAt
    -- Factor `φ` through the surjective map `T₀` and extend from `M` to `F` by Hahn–Banach.
    choose s hs using fun y : M ↦ y.property
    have hs' : ∀ y : M, T (s y) = y.val := hs
    have hwell : ∀ (y : M) (x : E), T x = y.val → φ x = φ (s y) := fun y x hx ↦ by
      have hker : x - s y ∈ LinearMap.ker T.toLinearMap := by
        change T (x - s y) = 0
        rw [map_sub, hx, hs' y, sub_self]
      simpa [sub_eq_zero] using hφ (x - s y) hker
    let ψ₀ₗ : M →ₗ[𝕜] 𝕜 :=
      { toFun := fun y ↦ φ (s y)
        map_add' := fun y₁ y₂ ↦ (hwell (y₁ + y₂) (s y₁ + s y₂)
          (by rw [map_add, hs' y₁, hs' y₂]; rfl)).symm.trans (map_add φ _ _)
        map_smul' := fun c y ↦ (hwell (c • y) (c • s y)
          (by rw [map_smul, hs' y]; rfl)).symm.trans (map_smul φ _ _) }
    have hψ₀_comp : ψ₀ₗ ∘ T₀ = φ := funext fun x ↦ (hwell (T₀ x) x rfl).symm
    have hψ₀_cont : Continuous ψ₀ₗ :=
      hT₀_quot.continuous_iff.2 (by rw [hψ₀_comp]; exact φ.continuous)
    have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
    have : LocallyConvexSpace 𝕜 F := TauCeti.locallyConvexSpace_RCLike_iff.2 inferInstance
    have : PolynormableSpace 𝕜 F := LocallyConvexSpace.toPolynormableSpace
    obtain ⟨ψ, hψ⟩ := StrongDual.exists_extension M ⟨ψ₀ₗ, hψ₀_cont⟩
    refine ⟨ψ, ContinuousLinearMap.ext fun x ↦ ?_⟩
    have hx := hψ (T₀ x)
    exact hx.trans (hwell (T₀ x) x rfl).symm

/-- If a continuous linear map `T : E →L[𝕜] F` into a Fréchet space has closed range, then the
range of its transpose `T.precomp 𝕜` is weak-star closed. -/
theorem isClosed_map_toWeakDual_range_precomp_of_isClosed_range (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range T.toLinearMap : Set F)) :
    IsClosed (((LinearMap.range (T.precomp 𝕜 : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).toLinearMap).map
      StrongDual.toWeakDual.toLinearMap : Submodule 𝕜 (WeakDual 𝕜 E)) : Set (WeakDual 𝕜 E)) := by
  rw [T.range_precomp_eq_orthogonalBilin_ker hT]
  exact Submodule.isClosed_map_orthogonalBilin_topDualPairing_flip _

end Forward

section BackwardHelpers

/-- Balancedness of `WeakDual.polar 𝕜 s`. -/
private lemma balanced_weakDual_polar {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (s : Set E) :
    Balanced 𝕜 (WeakDual.polar 𝕜 s) := by
  rintro c hc _ ⟨φ, hφ, rfl⟩
  rw [WeakDual.polar_def] at hφ ⊢
  intro x hx
  have h1 : ‖c‖ * ‖φ x‖ ≤ 1 := (mul_le_of_le_one_right (norm_nonneg c) (hφ x hx)).trans hc
  simpa only [smul_apply, smul_eq_mul, norm_mul] using h1

/-- Real convexity of `WeakDual.polar 𝕜 s`. -/
private lemma convex_real_weakDual_polar {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (s : Set E) :
    Convex ℝ (WeakDual.polar 𝕜 s) := by
  intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab
  rw [WeakDual.polar_def] at hφ₁ hφ₂ ⊢
  intro x hx
  have hle : ‖(a • φ₁ + b • φ₂) x‖ ≤ a * ‖φ₁ x‖ + b * ‖φ₂ x‖ := by
    calc ‖(a • φ₁ + b • φ₂) x‖
        = ‖(a : 𝕜) * φ₁ x + (b : 𝕜) * φ₂ x‖ := by
          simp only [add_apply, WeakDual.real_smul_apply]
      _ ≤ ‖(a : 𝕜) * φ₁ x‖ + ‖(b : 𝕜) * φ₂ x‖ := norm_add_le _ _
      _ = a * ‖φ₁ x‖ + b * ‖φ₂ x‖ := by
        simp [norm_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc ‖(a • φ₁ + b • φ₂) x‖
      ≤ a * 1 + b * 1 := hle.trans (add_le_add (mul_le_mul_of_nonneg_left (hφ₁ x hx) ha)
        (mul_le_mul_of_nonneg_left (hφ₂ x hx) hb))
    _ = 1 := by linarith

/-- Scaling a balanced convex set `A` absorbs `K ∩ W₁` once `K` is convex, `K ∩ (φ₀ +ᵥ W) ⊆ A`,
`W₁ + W₁ ⊆ W` is balanced, and `t • (-φ₀) ∈ W₁` for some `0 < t ≤ 1`. -/
private lemma subset_smul_of_inter_vadd_subset {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {K A W W₁ : Set (WeakDual 𝕜 E)} {φ₀ : WeakDual 𝕜 E}
    (hKc : Convex ℝ K) (hφ₀ : φ₀ ∈ K)
    (hAb : Balanced 𝕜 A) (hAc : Convex ℝ A) (hW₁b : Balanced 𝕜 W₁) (hW₁add : W₁ + W₁ ⊆ W)
    (hsub : K ∩ (φ₀ +ᵥ W) ⊆ A) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (htφ₀ : (t : 𝕜) • (-φ₀) ∈ W₁) :
    K ∩ W₁ ⊆ ((2 / t : ℝ) : 𝕜) • A := by
  have h0W₁ : (0 : WeakDual 𝕜 E) ∈ W₁ := by
    simpa using hW₁b 0 (by simp) ⟨(t : 𝕜) • (-φ₀), htφ₀, rfl⟩
  have hφ₀A : φ₀ ∈ A := hsub ⟨hφ₀, ⟨0, hW₁add ⟨0, h0W₁, 0, h0W₁, add_zero 0⟩, by simp⟩⟩
  intro φ ⟨hφK, hφW₁⟩
  have hKmem : (1 - t) • φ₀ + t • φ ∈ K := hKc hφ₀ hφK (by linarith) ht0.le (by linarith)
  have hWmem : (t : 𝕜) • φ + (t : 𝕜) • (-φ₀) ∈ W := by
    refine hW₁add ⟨(t : 𝕜) • φ, hW₁b (t : 𝕜) ?_ ⟨φ, hφW₁, rfl⟩, (t : 𝕜) • (-φ₀), htφ₀, rfl⟩
    simpa only [RCLike.norm_ofReal, abs_of_pos ht0] using ht1
  have hAmem : (1 - t) • φ₀ + t • φ ∈ A := by
    refine hsub ⟨hKmem, ⟨(t : 𝕜) • φ + (t : 𝕜) • (-φ₀), hWmem, ?_⟩⟩
    simp only [vadd_eq_add, ← WeakDual.real_smul_eq_coe_smul, smul_neg]
    module
  have hnegA : (-(1 - t) : 𝕜) • φ₀ ∈ A := by
    refine hAb (-(1 - t) : 𝕜) ?_ ⟨φ₀, hφ₀A, rfl⟩
    rw [norm_neg, ← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.norm_ofReal,
      abs_of_nonneg (by linarith)]
    linarith
  have hnegA' : (-(1 - t) : ℝ) • φ₀ ∈ A := by
    simpa only [WeakDual.real_smul_eq_coe_smul, RCLike.ofReal_neg, RCLike.ofReal_sub,
      RCLike.ofReal_one] using hnegA
  have hmid : (t / 2 : ℝ) • φ ∈ A := by
    have hconv := hAc hAmem hnegA' (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)
    convert hconv using 1
    simp only [smul_add, smul_smul]
    module
  refine ⟨(t / 2 : ℝ) • φ, hmid, ?_⟩
  dsimp only
  rw [← WeakDual.real_smul_eq_coe_smul, smul_smul, show (2 / t) * (t / 2) = 1 by field_simp,
    one_smul]

/-- Real convexity of `WeakDual.polar 𝕜 U₀ ∩ (R : Set (WeakDual 𝕜 E))`. -/
private lemma convex_real_polar_inter {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (U₀ : Set E) (R : Submodule 𝕜 (WeakDual 𝕜 E)) :
    Convex ℝ (WeakDual.polar 𝕜 U₀ ∩ (R : Set (WeakDual 𝕜 E))) :=
  (convex_real_weakDual_polar U₀).inter fun φ₁ hφ₁ φ₂ hφ₂ a b _ _ _ ↦ by
    rw [WeakDual.real_smul_eq_coe_smul, WeakDual.real_smul_eq_coe_smul]
    exact R.add_mem (R.smul_mem _ hφ₁) (R.smul_mem _ hφ₂)

/-- Real convexity of `f '' WeakDual.polar 𝕜 s`. -/
private lemma convex_real_image_polar {𝕜 E M : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
    (f : WeakDual 𝕜 M →ₗ[𝕜] WeakDual 𝕜 E) (s : Set M) :
    Convex ℝ (f '' WeakDual.polar 𝕜 s) := by
  rintro _ ⟨ψ₁, hψ₁, rfl⟩ _ ⟨ψ₂, hψ₂, rfl⟩ a b ha hb hab
  refine ⟨a • ψ₁ + b • ψ₂, convex_real_weakDual_polar s hψ₁ hψ₂ ha hb hab, ?_⟩
  simp only [map_add, WeakDual.real_smul_eq_coe_smul, map_smul]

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
  have hKconv : Convex ℝ K := convex_real_polar_inter U₀ R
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
  have hAb : Balanced 𝕜 (f '' WeakDual.polar 𝕜 (B n₀)) := by
    rintro c hc _ ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
    exact ⟨c • ψ, balanced_weakDual_polar (B n₀) c hc ⟨ψ, hψ, rfl⟩, map_smul f c ψ⟩
  refine ⟨t, ht0, n₀, W₁, hW₁m, hW₁o, hW₁b, ?_⟩
  exact subset_smul_of_inter_vadd_subset (K := K) hKconv hφ₀ hAb (convex_real_image_polar f (B n₀))
    hW₁b ((Set.add_subset_add hW₁sub hW₁sub).trans hW₀add) hsub ht0 (min_le_left _ _) htφ₀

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
  have hKb : Balanced 𝕜 K :=
    (balanced_weakDual_polar U₀).inter fun c _ y ⟨φ, hφ, hy⟩ ↦ hy ▸ R.smul_mem c hφ
  have hKconv : Convex ℝ K := convex_real_polar_inter U₀ R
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
  refine ⟨1 + 4 / t, by positivity, N, fun φ hφK ↦ ?_⟩
  obtain ⟨a, has, haW₁⟩ := Set.mem_iUnion₂.1 (hs hφK)
  have haK : a ∈ K := hsK a has
  have hdiffW₁ : φ - a ∈ W₁ := by obtain ⟨w, hw, hwa⟩ := haW₁; simpa [← hwa, vadd_eq_add] using hw
  have hneg : -a ∈ K := by simpa using hKb (-1 : 𝕜) (by simp) ⟨a, haK, rfl⟩
  have hconv := hKconv hφK hneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num)
  have hmidKW₁ : (2⁻¹ : ℝ) • (φ - a) ∈ K ∩ W₁ :=
    ⟨by simpa only [sub_eq_add_neg, smul_add] using hconv, by
      simpa only [WeakDual.real_smul_eq_coe_smul] using
        hW₁b ((2⁻¹ : ℝ) : 𝕜) (by norm_num) ⟨φ - a, hdiffW₁, rfl⟩⟩
  obtain ⟨u, huA, hu⟩ := hKW₁ hmidKW₁
  have hdiffA' : φ - a ∈ ((4 / t : ℝ) : 𝕜) • A' := by
    refine ⟨u, hBmono n₀ (le_max_left _ _) huA, ?_⟩
    calc ((4 / t : ℝ) : 𝕜) • u
        = ((2 : ℝ) : 𝕜) • (((2 / t : ℝ) : 𝕜) • u) := by rw [smul_smul]; congr 1; push_cast; ring
      _ = (2 : ℝ) • ((2⁻¹ : ℝ) • (φ - a)) := by
        rw [← WeakDual.real_smul_eq_coe_smul, show ((2 / t : ℝ) : 𝕜) • u = _ from hu]
      _ = φ - a := by rw [smul_smul]; norm_num
  have haA' : a ∈ A' := hBmono (mFun a) ((Finset.le_sup has).trans (le_max_right _ _)) (by
    dsimp only [mFun]; split_ifs
    exact (exists_mem_image_polar_of_hasAntitoneBasis f hB (hRf haK.2)).choose_spec)
  obtain ⟨v, hvA', hv⟩ := hdiffA'
  let C : ℝ := 1 + 4 / t
  have hC : 0 < C := by positivity
  refine ⟨C⁻¹ • a + (4 / t * C⁻¹) • v, (convex_real_image_polar f (B N)) haA' hvA'
    (by positivity) (by positivity) (by dsimp [C]; field_simp), ?_⟩
  calc ((C : ℝ) : 𝕜) • (C⁻¹ • a + (4 / t * C⁻¹) • v)
      = (C * C⁻¹) • a + (C * (4 / t * C⁻¹)) • v := by
        simp only [← WeakDual.real_smul_eq_coe_smul, smul_add, smul_smul]
    _ = a + ((4 / t : ℝ) : 𝕜) • v := by
        rw [mul_inv_cancel₀ hC.ne', one_smul, show C * (4 / t * C⁻¹) = 4 / t by field_simp,
          WeakDual.real_smul_eq_coe_smul]
    _ = φ := by rw [show ((4 / t : ℝ) : 𝕜) • v = φ - a from hv]; abel

/-- Unit balls of seminorms over `ℝ` or `ℂ` are absolutely convex. -/
private lemma absConvex_seminorm_ball_one {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] (p : Seminorm 𝕜 E) :
    AbsConvex 𝕜 (Seminorm.ball p 0 1) := by
  refine ⟨p.balanced_ball_zero 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨ra, hra, rfl⟩ := RCLike.nonneg_iff_exists_ofReal.1 ha
  obtain ⟨rb, hrb, rfl⟩ := RCLike.nonneg_iff_exists_ofReal.1 hb
  have hsum : ra + rb = 1 := by simpa using congrArg RCLike.re hab
  simpa only [← algebraMap_smul (R := ℝ) (A := 𝕜)] using (p.convex_ball 0 1) hx hy hra hrb hsum

/-- For a continuous linear map `T₀ : E →L[𝕜] M` between locally convex spaces over `𝕜` whose
transpose `T₀.precomp 𝕜` is injective with weak-star closed range, and `M` is first countable, the
closure of `T₀ '' U` is a zero-neighbourhood in `M` for every zero-neighbourhood `U` in `E`. -/
private lemma closure_image_mem_nhds_zero_of_baire {𝕜 E M : Type*} [RCLike 𝕜]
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
  have hU₀abs : AbsConvex 𝕜 U₀ := absConvex_seminorm_ball_one p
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
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F] [CompleteSpace F]
  [(𝓝 (0 : F)).IsCountablyGenerated] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [ContinuousSMul 𝕜 F]
  [LocallyConvexSpace ℝ F] [T2Space F]

/-- Precomposition with `T.codRestrict` into the closure of `range T` is injective. -/
private lemma injective_precomp_codRestrict_topologicalClosure {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] (T : E →L[𝕜] F) :
    let M : Submodule 𝕜 F := (LinearMap.range T.toLinearMap).topologicalClosure
    let T₀ : E →L[𝕜] M := T.codRestrict M fun x ↦ Submodule.le_topologicalClosure _ ⟨x, rfl⟩
    Function.Injective (T₀.precomp 𝕜 : StrongDual 𝕜 M →L[𝕜] StrongDual 𝕜 E) := by
  intro M T₀
  refine (injective_iff_map_eq_zero _).2 fun ψ hψ ↦ ContinuousLinearMap.ext fun ⟨y, hy⟩ ↦ ?_
  have hcl : IsClosed {z : M | ψ z = 0} := isClosed_singleton.preimage ψ.continuous
  have hdense : Dense {z : M | z.val ∈ LinearMap.range T.toLinearMap} := by
    refine dense_iff_inter_open.2 fun V hVo ⟨⟨z, hz⟩, hzV⟩ ↦ ?_
    rw [isOpen_induced_iff] at hVo
    obtain ⟨U, hUo, rfl⟩ := hVo
    obtain ⟨w, hwU, hwT⟩ := mem_closure_iff_nhds.1 hz U (hUo.mem_nhds hzV)
    exact ⟨⟨w, Submodule.le_topologicalClosure _ hwT⟩, hwU, hwT⟩
  have hsub : {z : M | z.val ∈ LinearMap.range T.toLinearMap} ⊆ {z : M | ψ z = 0} := by
    rintro z ⟨x, hx⟩
    rw [show z = T₀ x from Subtype.ext hx.symm]
    exact congr($hψ x)
  exact (closure_minimal hsub hcl) (hdense ⟨y, hy⟩)

/-- If the transpose `T.precomp 𝕜` of a continuous linear map between Fréchet spaces has
weak-star closed range, then `T` has closed range. -/
theorem isClosed_range_of_isClosed_map_toWeakDual_range_precomp (T : E →L[𝕜] F)
    (hR : IsClosed (((LinearMap.range
      (T.precomp 𝕜 : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).toLinearMap).map
      StrongDual.toWeakDual.toLinearMap : Submodule 𝕜 (WeakDual 𝕜 E)) : Set (WeakDual 𝕜 E))) :
    IsClosed (LinearMap.range T.toLinearMap : Set F) := by
  let M : Submodule 𝕜 F := (LinearMap.range T.toLinearMap).topologicalClosure
  have hM_closed : IsClosed (M : Set F) :=
    (LinearMap.range T.toLinearMap).isClosed_topologicalClosure
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have : IsUniformAddGroup M :=
    isUniformEmbedding_subtypeVal.isUniformInducing.isUniformAddGroup M.subtype
  have : (𝓝 (0 : M)).IsCountablyGenerated := by
    rw [nhds_induced]; exact Filter.comap.isCountablyGenerated _ _
  have : BaireSpace M := TauCeti.baireSpace_of_complete_isUniformAddGroup
  have := TauCeti.NormedRing.IsTate.of_nontriviallyNormedField 𝕜
  let T₀ : E →L[𝕜] M := T.codRestrict M fun x ↦ Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  have hT₀_inj := injective_precomp_codRestrict_topologicalClosure T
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
    fun U hU ↦ closure_image_mem_nhds_zero_of_baire T₀ hT₀_inj hR_closed hU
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

section Predual

variable [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁] [IsTopologicalAddGroup F₁]
  [ContinuousSMul 𝕜 F₁] [T1Space F₁] [Module ℝ F₁] [IsScalarTower ℝ 𝕜 F₁] [LocallyConvexSpace ℝ F₁]
  [BarrelledSpace 𝕜 F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂] [IsTopologicalAddGroup F₂]
  [ContinuousSMul 𝕜 F₂] [T1Space F₂] [Module ℝ F₂] [IsScalarTower ℝ 𝕜 F₂] [LocallyConvexSpace ℝ F₂]
  [BarrelledSpace 𝕜 F₂]

/-- The predual map `F₂ →L[𝕜] F₁` of a continuous linear map
`T : StrongDual 𝕜 F₁ →L[𝕜] StrongDual 𝕜 F₂` between strong duals of reflexive barrelled spaces,
obtained by conjugating `T.precomp 𝕜` with the canonical bidual identifications. -/
noncomputable def predualOfSurjectiveApplyₗ
    (h₁ : Function.Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      F₁ → StrongDual 𝕜 (StrongDual 𝕜 F₁)))
    (h₂ : Function.Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      F₂ → StrongDual 𝕜 (StrongDual 𝕜 F₂)))
    (T : StrongDual 𝕜 F₁ →L[𝕜] StrongDual 𝕜 F₂) : F₂ →L[𝕜] F₁ :=
  (TauCeti.strongBidualEquivOfSurjective h₁).symm.toContinuousLinearMap.comp
    ((T.precomp 𝕜).comp (TauCeti.strongBidualEquivOfSurjective h₂).toContinuousLinearMap)

/-- The strong transpose of `T.predualOfSurjectiveApplyₗ h₁ h₂` is `T`. -/
@[simp]
theorem precomp_predualOfSurjectiveApplyₗ
    (h₁ : Function.Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      F₁ → StrongDual 𝕜 (StrongDual 𝕜 F₁)))
    (h₂ : Function.Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      F₂ → StrongDual 𝕜 (StrongDual 𝕜 F₂)))
    (T : StrongDual 𝕜 F₁ →L[𝕜] StrongDual 𝕜 F₂) :
    (T.predualOfSurjectiveApplyₗ h₁ h₂).precomp 𝕜 = T := by
  ext φ y
  let e₁ := TauCeti.strongBidualEquivOfSurjective h₁
  let e₂ := TauCeti.strongBidualEquivOfSurjective h₂
  change φ (e₁.symm ((T.precomp 𝕜) (e₂ y))) = T φ y
  rw [← TauCeti.strongBidualEquivOfSurjective_apply_apply h₁, e₁.apply_symm_apply,
    precomp_apply, comp_apply, TauCeti.strongBidualEquivOfSurjective_apply_apply]

end Predual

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
    rw [← hST]; change φ (S y) = 0; rw [hy, map_zero]
  have hS_quot : IsQuotientMap S :=
    TauCeti.HasZeroSequenceOfUnits.isQuotientMap_of_complete S hS_surj S.continuous.continuousAt
      fun x ↦ (continuous_smul.comp (continuous_id.prodMk continuous_const)).continuousAt
  let eS : F₂ ≃L[𝕜] F₁ := ContinuousLinearEquiv.ofIsHomeomorph
    (LinearEquiv.ofBijective S.toLinearMap ⟨hS_inj, hS_surj⟩)
    (isHomeomorph_iff_isQuotientMap_injective.2 ⟨hS_quot, hS_inj⟩)
  refine ContinuousLinearEquiv.ofContinuousLinearMap T (eS.symm.toContinuousLinearMap.precomp 𝕜)
    ?_ ?_
  · ext ψ y
    rw [comp_apply, precomp_apply, ← hST, precomp_apply]
    change ψ (eS.symm (eS y)) = ψ y; rw [eS.symm_apply_apply]
  · ext φ x
    rw [comp_apply, ← hST, precomp_apply, precomp_apply]
    change φ (eS (eS.symm x)) = φ x; rw [eS.apply_symm_apply]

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
