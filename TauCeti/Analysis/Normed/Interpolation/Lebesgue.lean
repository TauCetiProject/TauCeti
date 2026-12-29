/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple
public import TauCeti.Analysis.Normed.Interpolation.KFunctional
public import TauCeti.Analysis.Normed.Interpolation.Regular
public import TauCeti.MeasureTheory.Function.Lp.L1AddLinfty
import TauCeti.Analysis.Normed.Interpolation.RealMethod.Contraction
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# The Lebesgue couple `(L^{p₀}, L^{p₁})`

For `1 ≤ p₀, p₁ ≤ ∞` the Lebesgue spaces `L^{p₀}(μ; E)` and `L^{p₁}(μ; E)` form a compatible
couple, `TauCeti.CompatibleCouple.lebesgue`, inside the common ambient space `L¹ + L^∞`
(`TauCeti.L1AddLinfty`). This is the couple whose complex and real interpolation spaces are the
`Lᵖ` and Lorentz spaces (Bergh–Löfström, Chapter 5). Its intersection is `L^{p₀} ∩ L^{p₁}`, the
pairs of functions agreeing almost everywhere (`TauCeti.CompatibleCouple.mem_lebesgue_inter_iff`),
and likewise for the couple `TauCeti.CompatibleCouple.lebesgueSubmodule` of a subspace of `L^{p₀}`
and a subspace of `L^{p₁}` (`TauCeti.CompatibleCouple.mem_lebesgueSubmodule_inter_iff`),
and its sum is `L^{p₀} + L^{p₁}`, in which two decompositions agree exactly when their sums agree
almost everywhere (`TauCeti.CompatibleCouple.lebesgue_fstToSum_add_sndToSum_eq_iff`), and a
decomposition is a function `g ∈ Lᵖ` exactly when its sum agrees with `g` almost everywhere
(`TauCeti.CompatibleCouple.lebesgue_sumSpaceEmbed_fstToSum_add_sndToSum_eq_ofLp_iff`). Maps
`L^{p₀} → L^{q₀}` and `L^{p₁} → L^{q₁}` that agree on functions agreeing almost everywhere agree on
the intersection, so form a map of Lebesgue couples
(`TauCeti.CompatibleCouple.lebesgue_fstToSum_eq_sndToSum`), and then `T₀ f₀ + T₁ f₁` depends
only on `f₀ + f₁` almost everywhere
(`TauCeti.CompatibleCouple.lebesgue_coeFn_add_ae_eq_of_ae_eq_add`). Composition with a
measure-preserving map is such a map of couples. Its extension to the sums is
`MeasureTheory.MeasurePreserving.lebesgueSumCompMeasurePreserving`, which composes the function
represented by a sum with the map
(`MeasureTheory.MeasurePreserving.toAEEqFun_lebesgueSumCompMeasurePreserving`). At the
exponents `1` and `∞` the couple has the same decompositions as `TauCeti.CompatibleCouple.l1Linfty`,
so the embedding of its sum space into `L¹ + L^∞` is a surjective isometry
(`TauCeti.CompatibleCouple.lebesgue_one_top_sumSpaceEmbed_surjective`,
`TauCeti.CompatibleCouple.norm_lebesgue_one_top_sumSpaceEmbed`).
For equal exponents the norm of the sum space is the `Lᵖ` norm
(`TauCeti.CompatibleCouple.eLpNorm_toAEEqFun_lebesgue_self`).
Any almost everywhere splitting `f₀ + f₁` of a function representing an element `v` of the sum
bounds the `K`-functional: `K(t, v) ≤ ‖f₀‖_{p₀} + t ‖f₁‖_{p₁}` for `t > 0`
(`TauCeti.CompatibleCouple.ofReal_kFunctional_lebesgue_le_eLpNorm_add_mul`). For finite exponents
the couple is regular (`TauCeti.CompatibleCouple.isRegular_lebesgue`): the simple functions with
support of finite measure lie in the intersection and are dense in both endpoints.

For `p₀ ≤ p ≤ p₁` the space `Lᵖ` is an intermediate space of the couple: there are continuous
injections

`L^{p₀} ∩ L^{p₁} → Lᵖ → L^{p₀} + L^{p₁}`,

`TauCeti.CompatibleCouple.lebesgueInterToLp` and `TauCeti.CompatibleCouple.lpToLebesgueSum`, of
norm at most `1` and `2` respectively, compatible with the embeddings into `L¹ + L^∞`, reducing to
the canonical maps at the endpoints `p = p₀` and `p = p₁`, and composing to the canonical
inclusion of the intersection into the sum
(`TauCeti.CompatibleCouple.lpToLebesgueSum_lebesgueInterToLp`). The norm bounds are
`‖f‖_p ≤ max (‖f‖_{p₀}, ‖f‖_{p₁})` (`MeasureTheory.eLpNorm_le_max_of_le_of_le`) and the
decomposition `Lᵖ ⊆ L^{p₀} + L^{p₁}` with both parts of norm at most `‖f‖_p`
(`MeasureTheory.Lp.exists_add_ae_eq_of_le_of_le`).

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §2.3 and §5.1.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable (𝕜 E : Type*) {α : Type*} {mα : MeasurableSpace α} (μ : Measure α) [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- The Lebesgue couple `(L^{p₀}, L^{p₁})` for `1 ≤ p₀, p₁ ≤ ∞`, with both spaces embedded in the
common ambient space `L¹ + L^∞` by `TauCeti.L1AddLinfty.ofLp`. -/
def lebesgue : CompatibleCouple 𝕜 (Lp E p₀ μ) (Lp E p₁ μ) (L1AddLinfty 𝕜 E μ) where
  embed₀ := L1AddLinfty.ofLp
  embed₁ := L1AddLinfty.ofLp
  embed₀_injective := L1AddLinfty.ofLp_injective
  embed₁_injective := L1AddLinfty.ofLp_injective

variable {𝕜 E μ p₀ p₁}

@[simp]
theorem lebesgue_embed₀ : (lebesgue 𝕜 E μ p₀ p₁).embed₀ = L1AddLinfty.ofLp :=
  (rfl)

@[simp]
theorem lebesgue_embed₁ : (lebesgue 𝕜 E μ p₀ p₁).embed₁ = L1AddLinfty.ofLp :=
  (rfl)

/-- The intersection of the Lebesgue couple consists of the pairs of functions that agree almost
everywhere: it is `L^{p₀} ∩ L^{p₁}`. -/
theorem mem_lebesgue_inter_iff {x : Lp E p₀ μ × Lp E p₁ μ} :
    x ∈ (lebesgue 𝕜 E μ p₀ p₁).inter ↔ ⇑x.1 =ᵐ[μ] ⇑x.2 := by
  rw [mem_inter_iff, lebesgue_embed₀, lebesgue_embed₁, L1AddLinfty.ofLp_eq_ofLp_iff]

/-- The couple of a subspace `S` of `L^{p₀}` and a subspace `T` of `L^{p₁}`, both embedded in
`L¹ + L^∞` as in the Lebesgue couple. -/
def lebesgueSubmodule (S : Submodule 𝕜 (Lp E p₀ μ)) (T : Submodule 𝕜 (Lp E p₁ μ)) :
    CompatibleCouple 𝕜 S T (L1AddLinfty 𝕜 E μ) where
  embed₀ := L1AddLinfty.ofLp.comp S.subtypeL
  embed₁ := L1AddLinfty.ofLp.comp T.subtypeL
  embed₀_injective := L1AddLinfty.ofLp_injective.comp Subtype.val_injective
  embed₁_injective := L1AddLinfty.ofLp_injective.comp Subtype.val_injective

section LebesgueSubmodule

variable {S : Submodule 𝕜 (Lp E p₀ μ)} {T : Submodule 𝕜 (Lp E p₁ μ)}

@[simp]
theorem lebesgueSubmodule_embed₀ :
    (lebesgueSubmodule S T).embed₀ = L1AddLinfty.ofLp.comp S.subtypeL :=
  (rfl)

@[simp]
theorem lebesgueSubmodule_embed₁ :
    (lebesgueSubmodule S T).embed₁ = L1AddLinfty.ofLp.comp T.subtypeL :=
  (rfl)

/-- The intersection of the couple of a subspace `S` of `L^{p₀}` and a subspace `T` of `L^{p₁}`
consists of the pairs of an element of `S` and an element of `T` that agree almost everywhere. -/
theorem mem_lebesgueSubmodule_inter_iff {x : S × T} :
    x ∈ (lebesgueSubmodule S T).inter ↔ ⇑(x.1 : Lp E p₀ μ) =ᵐ[μ] ⇑(x.2 : Lp E p₁ μ) :=
  (mem_inter_iff _).trans L1AddLinfty.ofLp_eq_ofLp_iff

end LebesgueSubmodule

/-- Two decompositions `f₀ + f₁` and `g₀ + g₁` give the same element of `L^{p₀} + L^{p₁}` exactly
when the sums agree almost everywhere. -/
theorem lebesgue_fstToSum_add_sndToSum_eq_iff {f₀ g₀ : Lp E p₀ μ} {f₁ g₁ : Lp E p₁ μ} :
    (lebesgue 𝕜 E μ p₀ p₁).fstToSum f₀ + (lebesgue 𝕜 E μ p₀ p₁).sndToSum f₁ =
        (lebesgue 𝕜 E μ p₀ p₁).fstToSum g₀ + (lebesgue 𝕜 E μ p₀ p₁).sndToSum g₁ ↔
      ⇑f₀ + ⇑f₁ =ᵐ[μ] ⇑g₀ + ⇑g₁ := by
  simp only [← (lebesgue 𝕜 E μ p₀ p₁).sumSpaceEmbed_injective.eq_iff,
    ← (l1Linfty 𝕜 E μ).sumSpaceEmbed_injective.eq_iff, map_add, sumSpaceEmbed_fstToSum,
    sumSpaceEmbed_sndToSum, lebesgue_embed₀, lebesgue_embed₁, L1AddLinfty.sumSpaceEmbed_ofLp]
  exact L1AddLinfty.lpToAmbient_add_lpToAmbient_eq_add_iff 𝕜

/-- A decomposition `f₀ + f₁` in `L^{p₀} + L^{p₁}` is the function `g ∈ Lᵖ` of `L¹ + L^∞` exactly
when `f₀ + f₁ = g` almost everywhere. -/
theorem lebesgue_sumSpaceEmbed_fstToSum_add_sndToSum_eq_ofLp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f₀ : Lp E p₀ μ} {f₁ : Lp E p₁ μ} {g : Lp E p μ} :
    (lebesgue 𝕜 E μ p₀ p₁).sumSpaceEmbed
        ((lebesgue 𝕜 E μ p₀ p₁).fstToSum f₀ + (lebesgue 𝕜 E μ p₀ p₁).sndToSum f₁) =
      L1AddLinfty.ofLp g ↔ ⇑f₀ + ⇑f₁ =ᵐ[μ] ⇑g := by
  simp only [← (l1Linfty 𝕜 E μ).sumSpaceEmbed_injective.eq_iff, map_add, sumSpaceEmbed_fstToSum,
    sumSpaceEmbed_sndToSum, lebesgue_embed₀, lebesgue_embed₁, L1AddLinfty.sumSpaceEmbed_ofLp]
  exact L1AddLinfty.lpToAmbient_add_lpToAmbient_eq_iff 𝕜

/-- Maps of Lebesgue spaces `T₀ : L^{p₀} → L^{q₀}` and `T₁ : L^{p₁} → L^{q₁}` that agree almost
everywhere on functions agreeing almost everywhere form a map of the Lebesgue couples: they agree on
the intersection `L^{p₀} ∩ L^{p₁}`, as maps into the sum `L^{q₀} + L^{q₁}`. -/
theorem lebesgue_fstToSum_eq_sndToSum {F β : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {mβ : MeasurableSpace β} {ν : Measure β} {q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    (T₀ : Lp E p₀ μ →L[𝕜] Lp F q₀ ν) (T₁ : Lp E p₁ μ →L[𝕜] Lp F q₁ ν)
    (h : ∀ (f₀ : Lp E p₀ μ) (f₁ : Lp E p₁ μ), ⇑f₀ =ᵐ[μ] ⇑f₁ → ⇑(T₀ f₀) =ᵐ[ν] ⇑(T₁ f₁))
    (x : (lebesgue 𝕜 E μ p₀ p₁).inter) :
    (lebesgue 𝕜 F ν q₀ q₁).fstToSum (T₀ ((lebesgue 𝕜 E μ p₀ p₁).interFst x)) =
      (lebesgue 𝕜 F ν q₀ q₁).sndToSum (T₁ ((lebesgue 𝕜 E μ p₀ p₁).interSnd x)) := by
  refine sumSpace_ext _ ?_
  rw [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, lebesgue_embed₀, lebesgue_embed₁,
    L1AddLinfty.ofLp_eq_ofLp_iff, interFst_apply, interSnd_apply]
  exact h _ _ (mem_lebesgue_inter_iff.1 x.property)

/-- For maps of Lebesgue spaces `T₀ : L^{p₀} → L^{q₀}` and `T₁ : L^{p₁} → L^{q₁}` that agree almost
everywhere on functions agreeing almost everywhere, the sum `T₀ f₀ + T₁ f₁` depends only on the sum
`f₀ + f₁`: it is the value at `f₀ + f₁` of the extension of `(T₀, T₁)` to the sum
`L^{p₀} + L^{p₁}`. -/
theorem lebesgue_coeFn_add_ae_eq_of_ae_eq_add {F β : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {mβ : MeasurableSpace β} {ν : Measure β} {q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ q₀)]
    [Fact (1 ≤ q₁)] (T₀ : Lp E p₀ μ →L[𝕜] Lp F q₀ ν) (T₁ : Lp E p₁ μ →L[𝕜] Lp F q₁ ν)
    (h : ∀ (f₀ : Lp E p₀ μ) (f₁ : Lp E p₁ μ), ⇑f₀ =ᵐ[μ] ⇑f₁ → ⇑(T₀ f₀) =ᵐ[ν] ⇑(T₁ f₁))
    {f₀ g₀ : Lp E p₀ μ} {f₁ g₁ : Lp E p₁ μ} (hfg : ⇑f₀ + ⇑f₁ =ᵐ[μ] ⇑g₀ + ⇑g₁) :
    ⇑(T₀ f₀) + ⇑(T₁ f₁) =ᵐ[ν] ⇑(T₀ g₀) + ⇑(T₁ g₁) := by
  let D := lebesgue 𝕜 E μ p₀ p₁
  let C := lebesgue 𝕜 F ν q₀ q₁
  -- The extension of `(T₀, T₁)` to the sum `L^{p₀} + L^{p₁}`.
  let S := D.sumLift (C.fstToSum.comp T₀) (C.sndToSum.comp T₁)
    (lebesgue_fstToSum_eq_sndToSum T₀ T₁ h)
  have hS₀ (f : Lp E p₀ μ) : S (D.fstToSum f) = C.fstToSum (T₀ f) := sumLift_fstToSum _ _ _ _ f
  have hS₁ (f : Lp E p₁ μ) : S (D.sndToSum f) = C.sndToSum (T₁ f) := sumLift_sndToSum _ _ _ _ f
  refine (lebesgue_fstToSum_add_sndToSum_eq_iff (𝕜 := 𝕜)).1 ?_
  rw [← hS₀, ← hS₁, ← hS₀, ← hS₁, ← map_add, ← map_add,
    lebesgue_fstToSum_add_sndToSum_eq_iff.2 hfg]

section CompMeasurePreserving

variable {β : Type*} {mβ : MeasurableSpace β} {ν : Measure β} {T : α → β}

/-- Composition with a measure-preserving map, as a continuous linear map
`L^{p₀}(ν) + L^{p₁}(ν) → L^{p₀}(μ) + L^{p₁}(μ)` between the sums of the Lebesgue couples. -/
def _root_.MeasureTheory.MeasurePreserving.lebesgueSumCompMeasurePreserving
    (hT : MeasurePreserving T μ ν) :
    (lebesgue 𝕜 E ν p₀ p₁).SumSpace →L[𝕜] (lebesgue 𝕜 E μ p₀ p₁).SumSpace :=
  (lebesgue 𝕜 E ν p₀ p₁).sumLift
    ((lebesgue 𝕜 E μ p₀ p₁).fstToSum.comp
      (Lp.compMeasurePreservingₗᵢ 𝕜 T hT).toContinuousLinearMap)
    ((lebesgue 𝕜 E μ p₀ p₁).sndToSum.comp
      (Lp.compMeasurePreservingₗᵢ 𝕜 T hT).toContinuousLinearMap)
    (lebesgue_fstToSum_eq_sndToSum _ _ fun f g hfg ↦
      (Lp.coeFn_compMeasurePreserving f hT).trans
        ((hT.quasiMeasurePreserving.ae_eq_comp hfg).trans
          (Lp.coeFn_compMeasurePreserving g hT).symm))

@[simp]
theorem _root_.MeasureTheory.MeasurePreserving.lebesgueSumCompMeasurePreserving_fstToSum
    (hT : MeasurePreserving T μ ν) (f : Lp E p₀ ν) :
    hT.lebesgueSumCompMeasurePreserving ((lebesgue 𝕜 E ν p₀ p₁).fstToSum f) =
      (lebesgue 𝕜 E μ p₀ p₁).fstToSum (Lp.compMeasurePreservingₗᵢ 𝕜 T hT f) :=
  sumLift_fstToSum _ _ _ _ f

@[simp]
theorem _root_.MeasureTheory.MeasurePreserving.lebesgueSumCompMeasurePreserving_sndToSum
    (hT : MeasurePreserving T μ ν) (f : Lp E p₁ ν) :
    hT.lebesgueSumCompMeasurePreserving ((lebesgue 𝕜 E ν p₀ p₁).sndToSum f) =
      (lebesgue 𝕜 E μ p₀ p₁).sndToSum (Lp.compMeasurePreservingₗᵢ 𝕜 T hT f) :=
  sumLift_sndToSum _ _ _ _ f

/-- On the represented functions, the map of sums induced by `T` is composition with `T`. -/
@[simp]
theorem _root_.MeasureTheory.MeasurePreserving.toAEEqFun_lebesgueSumCompMeasurePreserving
    (hT : MeasurePreserving T μ ν) (v : (lebesgue 𝕜 E ν p₀ p₁).SumSpace) :
    L1AddLinfty.toAEEqFun 𝕜
        ((lebesgue 𝕜 E μ p₀ p₁).sumSpaceEmbed (hT.lebesgueSumCompMeasurePreserving v)) =
      (L1AddLinfty.toAEEqFun 𝕜 ((lebesgue 𝕜 E ν p₀ p₁).sumSpaceEmbed v)).compMeasurePreserving
        T hT := by
  obtain ⟨f, g, rfl⟩ := (lebesgue 𝕜 E ν p₀ p₁).exists_fstToSum_add_sndToSum_eq v
  simp only [map_add, hT.lebesgueSumCompMeasurePreserving_fstToSum,
    hT.lebesgueSumCompMeasurePreserving_sndToSum, sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum,
    lebesgue_embed₀, lebesgue_embed₁, L1AddLinfty.toAEEqFun_ofLp]
  refine AEEqFun.ext ((AEEqFun.coeFn_add _ _).trans ?_)
  exact ((Lp.coeFn_compMeasurePreserving f hT).add (Lp.coeFn_compMeasurePreserving g hT)).trans
    ((hT.quasiMeasurePreserving.ae_eq_comp (AEEqFun.coeFn_add _ _)).symm.trans
      (AEEqFun.coeFn_compMeasurePreserving _ hT).symm)

end CompMeasurePreserving

/-- The Lebesgue couple `(L¹, L^∞)` and `l1Linfty` have the same decompositions: the embedding of
the sum space of the former into `L¹ + L^∞` sends `g + h` to `g + h`. -/
theorem lebesgue_one_top_sumSpaceEmbed_fstToSum_add_sndToSum (g : Lp E 1 μ) (h : Lp E ∞ μ) :
    (lebesgue 𝕜 E μ 1 ∞).sumSpaceEmbed
        ((lebesgue 𝕜 E μ 1 ∞).fstToSum g + (lebesgue 𝕜 E μ 1 ∞).sndToSum h) =
      (l1Linfty 𝕜 E μ).fstToSum g + (l1Linfty 𝕜 E μ).sndToSum h := by
  rw [map_add, sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, lebesgue_embed₀,
    lebesgue_embed₁, L1AddLinfty.ofLp_eq_fstToSum, L1AddLinfty.ofLp_eq_sndToSum]

/-- The embedding of the sum space of the Lebesgue couple `(L¹, L^∞)` into `L¹ + L^∞` is
surjective. -/
theorem lebesgue_one_top_sumSpaceEmbed_surjective :
    Function.Surjective (lebesgue 𝕜 E μ 1 ∞).sumSpaceEmbed := fun u => by
  obtain ⟨g, h, hgh⟩ := (l1Linfty 𝕜 E μ).exists_fstToSum_add_sndToSum_eq u
  exact ⟨_, (lebesgue_one_top_sumSpaceEmbed_fstToSum_add_sndToSum g h).trans hgh⟩

/-- The embedding of the sum space of the Lebesgue couple `(L¹, L^∞)` into `L¹ + L^∞` is
norm-preserving. -/
theorem norm_lebesgue_one_top_sumSpaceEmbed (v : (lebesgue 𝕜 E μ 1 ∞).SumSpace) :
    ‖(lebesgue 𝕜 E μ 1 ∞).sumSpaceEmbed v‖ = ‖v‖ := by
  refine le_antisymm ((lebesgue 𝕜 E μ 1 ∞).le_norm_sumSpace_iff.2 fun g h hgh => ?_)
    ((l1Linfty 𝕜 E μ).le_norm_sumSpace_iff.2 fun g h hgh => ?_)
  · rw [← hgh, lebesgue_one_top_sumSpaceEmbed_fstToSum_add_sndToSum]
    exact norm_fstToSum_add_sndToSum_le _ g h
  · rw [← (lebesgue 𝕜 E μ 1 ∞).sumSpaceEmbed_injective
      ((lebesgue_one_top_sumSpaceEmbed_fstToSum_add_sndToSum g h).trans hgh)]
    exact norm_fstToSum_add_sndToSum_le _ g h

/-- For equal exponents, the `Lᵖ` norm of a function of the sum space `Lᵖ + Lᵖ` is its norm in the
sum space. -/
theorem eLpNorm_toAEEqFun_lebesgue_self {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : (lebesgue 𝕜 E μ p p).SumSpace) :
    eLpNorm (L1AddLinfty.toAEEqFun 𝕜 ((lebesgue 𝕜 E μ p p).sumSpaceEmbed v)) p μ =
      ENNReal.ofReal ‖v‖ := by
  -- The identity of `Lᵖ` is compatible with the two embeddings, so `v = f₀ + f₁` is the image of
  -- one function of `Lᵖ`, whose norm in the sum space is its `Lᵖ` norm.
  have hι (f : Lp E p μ) :
      (lebesgue 𝕜 E μ p p).embed₀ (id f) = (lebesgue 𝕜 E μ p p).embed₁ f := by simp
  obtain ⟨f₀, f₁, rfl⟩ := (lebesgue 𝕜 E μ p p).exists_fstToSum_add_sndToSum_eq v
  rw [← fstToSum_eq_sndToSum hι f₁, ← map_add, norm_fstToSum_of_norm_le hι fun _ ↦ le_rfl,
    sumSpaceEmbed_fstToSum, lebesgue_embed₀, L1AddLinfty.toAEEqFun_ofLp, ← Lp.eNorm_def,
    ofReal_norm]

/-- Any almost everywhere splitting `f₀ + f₁ = f` of a function `f` representing an element `v` of
`L^{p₀} + L^{p₁}` bounds the `K`-functional at `t > 0` by `‖f₀‖_{p₀} + t ‖f₁‖_{p₁}`. -/
theorem ofReal_kFunctional_lebesgue_le_eLpNorm_add_mul {v : (lebesgue 𝕜 E μ p₀ p₁).SumSpace}
    {f f₀ f₁ : α → E}
    (hv : ⇑(L1AddLinfty.toAEEqFun 𝕜 ((lebesgue 𝕜 E μ p₀ p₁).sumSpaceEmbed v)) =ᵐ[μ] f)
    (hsum : f₀ + f₁ =ᵐ[μ] f) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal ((lebesgue 𝕜 E μ p₀ p₁).kFunctional t v) ≤
      eLpNorm f₀ p₀ μ + ENNReal.ofReal t * eLpNorm f₁ p₁ μ := by
  by_cases hfin : eLpNorm f₀ p₀ μ + ENNReal.ofReal t * eLpNorm f₁ p₁ μ = ∞
  · rw [hfin]
    exact le_top
  obtain ⟨h₀, h₁⟩ := memLp_of_eLpNorm_add_mul_ne_top
    (zero_lt_one.trans_le Fact.out).ne' (zero_lt_one.trans_le Fact.out).ne' ht hfin
  have hdec : (lebesgue 𝕜 E μ p₀ p₁).fstToSum (h₀.toLp f₀) +
      (lebesgue 𝕜 E μ p₀ p₁).sndToSum (h₁.toLp f₁) = v := by
    refine (lebesgue 𝕜 E μ p₀ p₁).sumSpaceEmbed_injective (L1AddLinfty.toAEEqFun_injective ?_)
    rw [map_add, sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, lebesgue_embed₀, lebesgue_embed₁,
      map_add, L1AddLinfty.toAEEqFun_ofLp, L1AddLinfty.toAEEqFun_ofLp]
    refine AEEqFun.ext ?_
    filter_upwards [AEEqFun.coeFn_add (h₀.toLp f₀ : α →ₘ[μ] E) (h₁.toLp f₁), h₀.coeFn_toLp,
      h₁.coeFn_toLp, hsum, hv] with x hx hx₀ hx₁ hxs hxv
    rw [hx, Pi.add_apply, hxv, ← hxs, Pi.add_apply, ← hx₀, ← hx₁]
  calc ENNReal.ofReal ((lebesgue 𝕜 E μ p₀ p₁).kFunctional t v)
      ≤ ENNReal.ofReal (‖h₀.toLp f₀‖ + t * ‖h₁.toLp f₁‖) :=
        ENNReal.ofReal_le_ofReal (kFunctional_le ht.le hdec)
    _ = eLpNorm f₀ p₀ μ + ENNReal.ofReal t * eLpNorm f₁ p₁ μ := by
        rw [Lp.ofReal_norm_add_mul_norm _ _ ht.le, eLpNorm_congr_ae h₀.coeFn_toLp,
          eLpNorm_congr_ae h₁.coeFn_toLp]

section Regular

/-- A function of `L^{p₀}` comes from the intersection exactly when it also lies in `L^{p₁}`. -/
theorem mem_range_lebesgue_interFst_iff {f : Lp E p₀ μ} :
    f ∈ Set.range (lebesgue 𝕜 E μ p₀ p₁).interFst ↔ MemLp f p₁ μ :=
  ⟨by
      rintro ⟨x, rfl⟩
      rw [interFst_apply]
      exact (Lp.memLp x.val.2).ae_eq (mem_lebesgue_inter_iff.1 x.property).symm,
    fun hf => ⟨⟨(f, hf.toLp f), mem_lebesgue_inter_iff.2 hf.coeFn_toLp.symm⟩, interFst_apply _ _⟩⟩

/-- A function of `L^{p₁}` comes from the intersection exactly when it also lies in `L^{p₀}`. -/
theorem mem_range_lebesgue_interSnd_iff {f : Lp E p₁ μ} :
    f ∈ Set.range (lebesgue 𝕜 E μ p₀ p₁).interSnd ↔ MemLp f p₀ μ :=
  ⟨by
      rintro ⟨x, rfl⟩
      rw [interSnd_apply]
      exact (Lp.memLp x.val.1).ae_eq (mem_lebesgue_inter_iff.1 x.property),
    fun hf => ⟨⟨(hf.toLp f, f), mem_lebesgue_inter_iff.2 hf.coeFn_toLp⟩, interSnd_apply _ _⟩⟩

/-- For finite exponents the Lebesgue couple `(L^{p₀}, L^{p₁})` is regular: the simple functions
with support of finite measure lie in `L^{p₀} ∩ L^{p₁}` and are dense in `L^{p₀}` and in
`L^{p₁}`. The hypotheses cannot be dropped in general: for Lebesgue measure on `ℝ` with
`p₀ < ∞` and `p₁ = ∞`, every element of the intersection is at `L^∞` distance at least `1 / 2`
from the constant function `1`. -/
theorem isRegular_lebesgue (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞) : (lebesgue 𝕜 E μ p₀ p₁).IsRegular :=
  ⟨(Lp.dense_setOf_memLp hp₀ p₁).mono fun _ => mem_range_lebesgue_interFst_iff.2,
    (Lp.dense_setOf_memLp hp₁ p₀).mono fun _ => mem_range_lebesgue_interSnd_iff.2⟩

end Regular

section Intermediate

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The inclusion `Lᵖ → L^{p₀} + L^{p₁}` for `p₀ ≤ p ≤ p₁`, of norm at most `2`
(`TauCeti.CompatibleCouple.norm_lpToLebesgueSum_le`): `f` is sent to `g + h` for a decomposition
`f = g + h` with `g ∈ L^{p₀}` and `h ∈ L^{p₁}`. -/
def lpToLebesgueSum (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁) :
    Lp E p μ →L[𝕜] (lebesgue 𝕜 E μ p₀ p₁).SumSpace :=
  (lebesgue 𝕜 E μ p₀ p₁).toSum (L1AddLinfty.ofLp : Lp E p μ →L[𝕜] L1AddLinfty 𝕜 E μ) 2
    fun f => by
      obtain ⟨g, h, hgh, hg, hh⟩ :=
        Lp.exists_add_ae_eq_of_le_of_le f (zero_lt_one.trans_le Fact.out).ne' h₀ h₁
      refine ⟨(lebesgue 𝕜 E μ p₀ p₁).fstToSum g + (lebesgue 𝕜 E μ p₀ p₁).sndToSum h, ?_,
        (norm_fstToSum_add_sndToSum_le _ _ _).trans (by linarith)⟩
      apply (l1Linfty 𝕜 E μ).sumSpace_ext
      simpa only [map_add, sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, lebesgue_embed₀,
        lebesgue_embed₁, L1AddLinfty.sumSpaceEmbed_ofLp, ContinuousLinearMap.coe_coe] using
        (L1AddLinfty.lpToAmbient_add_lpToAmbient_eq_iff 𝕜).2 hgh

@[simp]
theorem sumSpaceEmbed_lpToLebesgueSum (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁) (f : Lp E p μ) :
    (lebesgue 𝕜 E μ p₀ p₁).sumSpaceEmbed (lpToLebesgueSum h₀ h₁ f) = L1AddLinfty.ofLp f :=
  sumSpaceEmbed_toSum _ _ _ _ f

/-- Every decomposition `f = g + h` with `g ∈ L^{p₀}` and `h ∈ L^{p₁}` represents the image of `f`
in the sum space. -/
theorem lpToLebesgueSum_eq_fstToSum_add_sndToSum (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁) {f : Lp E p μ}
    {g : Lp E p₀ μ} {h : Lp E p₁ μ} (hgh : ⇑g + ⇑h =ᵐ[μ] f) :
    lpToLebesgueSum h₀ h₁ f =
      (lebesgue 𝕜 E μ p₀ p₁).fstToSum g + (lebesgue 𝕜 E μ p₀ p₁).sndToSum h := by
  refine (lebesgue 𝕜 E μ p₀ p₁).sumSpace_ext ?_
  apply (l1Linfty 𝕜 E μ).sumSpace_ext
  simpa only [map_add, sumSpaceEmbed_lpToLebesgueSum, sumSpaceEmbed_fstToSum,
    sumSpaceEmbed_sndToSum, lebesgue_embed₀, lebesgue_embed₁, L1AddLinfty.sumSpaceEmbed_ofLp,
    ContinuousLinearMap.coe_coe] using
    ((L1AddLinfty.lpToAmbient_add_lpToAmbient_eq_iff 𝕜).2 hgh).symm

theorem norm_lpToLebesgueSum_le (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁) (f : Lp E p μ) :
    ‖(lpToLebesgueSum h₀ h₁ f : (lebesgue 𝕜 E μ p₀ p₁).SumSpace)‖ ≤ 2 * ‖f‖ :=
  norm_toSum_le _ _ _ _ f

theorem lpToLebesgueSum_injective (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁) :
    Function.Injective (lpToLebesgueSum h₀ h₁ : Lp E p μ → (lebesgue 𝕜 E μ p₀ p₁).SumSpace) :=
  toSum_injective _ _ _ _ L1AddLinfty.ofLp_injective

omit [Fact (1 ≤ p)] in
private theorem memLp_inter_fst (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁) (x : (lebesgue 𝕜 E μ p₀ p₁).inter) :
    MemLp (x : Lp E p₀ μ × Lp E p₁ μ).1 p μ :=
  (Lp.memLp _).of_le_of_le ((Lp.memLp (x : Lp E p₀ μ × Lp E p₁ μ).2).ae_eq
      (mem_lebesgue_inter_iff.1 x.property).symm)
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p₀)).ne' h₀ h₁

omit [Fact (1 ≤ p)] in
private theorem norm_toLp_inter_fst_le (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁)
    (x : (lebesgue 𝕜 E μ p₀ p₁).inter) : ‖(memLp_inter_fst h₀ h₁ x).toLp _‖ ≤ ‖x‖ := by
  rw [Lp.norm_toLp, norm_inter]
  have h := eLpNorm_le_max_of_le_of_le (f := (x : Lp E p₀ μ × Lp E p₁ μ).1) (μ := μ)
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p₀)).ne' h₀ h₁
  rw [eLpNorm_congr_ae (p := p₁) (mem_lebesgue_inter_iff.1 x.property)] at h
  calc (eLpNorm (x : Lp E p₀ μ × Lp E p₁ μ).1 p μ).toReal
      ≤ (max (eLpNorm (x : Lp E p₀ μ × Lp E p₁ μ).1 p₀ μ)
          (eLpNorm (x : Lp E p₀ μ × Lp E p₁ μ).2 p₁ μ)).toReal :=
        ENNReal.toReal_mono (max_lt (Lp.memLp _).eLpNorm_lt_top (Lp.memLp _).eLpNorm_lt_top).ne h
    _ = max ‖(x : Lp E p₀ μ × Lp E p₁ μ).1‖ ‖(x : Lp E p₀ μ × Lp E p₁ μ).2‖ := by
      rw [ENNReal.toReal_max (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)]
      simp [Lp.norm_def]

/-- The inclusion `L^{p₀} ∩ L^{p₁} → Lᵖ` for `p₀ ≤ p ≤ p₁`, of norm at most `1`
(`TauCeti.CompatibleCouple.norm_lebesgueInterToLp_le`). -/
def lebesgueInterToLp (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁) :
    (lebesgue 𝕜 E μ p₀ p₁).inter →L[𝕜] Lp E p μ :=
  LinearMap.mkContinuous
    { toFun x := (memLp_inter_fst h₀ h₁ x).toLp _
      map_add' x y := by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_add _ _)
      map_smul' c x := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_smul _ _) }
    1 fun x => (norm_toLp_inter_fst_le h₀ h₁ x).trans_eq (one_mul _).symm

theorem coeFn_lebesgueInterToLp (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁) (x : (lebesgue 𝕜 E μ p₀ p₁).inter) :
    ⇑(lebesgueInterToLp h₀ h₁ x) =ᵐ[μ] ⇑(x : Lp E p₀ μ × Lp E p₁ μ).1 :=
  (memLp_inter_fst h₀ h₁ x).coeFn_toLp

theorem norm_lebesgueInterToLp_le (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁)
    (x : (lebesgue 𝕜 E μ p₀ p₁).inter) : ‖lebesgueInterToLp h₀ h₁ x‖ ≤ ‖x‖ :=
  norm_toLp_inter_fst_le h₀ h₁ x

theorem lebesgueInterToLp_injective (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁) :
    Function.Injective (lebesgueInterToLp h₀ h₁ : (lebesgue 𝕜 E μ p₀ p₁).inter → Lp E p μ) := by
  intro x y hxy
  have h₀' : ⇑(x : Lp E p₀ μ × Lp E p₁ μ).1 =ᵐ[μ] ⇑(y : Lp E p₀ μ × Lp E p₁ μ).1 :=
    (coeFn_lebesgueInterToLp h₀ h₁ x).symm.trans
      (hxy ▸ coeFn_lebesgueInterToLp h₀ h₁ y)
  refine Subtype.ext (Prod.ext (Lp.ext h₀') (Lp.ext ?_))
  exact (mem_lebesgue_inter_iff.1 x.property).symm.trans (h₀'.trans
      (mem_lebesgue_inter_iff.1 y.property))

/-- The inclusion `L^{p₀} ∩ L^{p₁} → Lᵖ` is compatible with the embeddings into `L¹ + L^∞`. -/
@[simp]
theorem ofLp_lebesgueInterToLp (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁) (x : (lebesgue 𝕜 E μ p₀ p₁).inter) :
    (L1AddLinfty.ofLp (lebesgueInterToLp h₀ h₁ x) : L1AddLinfty 𝕜 E μ) =
      L1AddLinfty.ofLp (x : Lp E p₀ μ × Lp E p₁ μ).1 :=
  L1AddLinfty.ofLp_eq_ofLp_iff.2 (coeFn_lebesgueInterToLp h₀ h₁ x)

/-- At the endpoint `p = p₀`, the inclusion `L^{p₀} ∩ L^{p₁} → Lᵖ` is the canonical one. -/
theorem lebesgueInterToLp_eq_interFst (h₁ : p₀ ≤ p₁) (x : (lebesgue 𝕜 E μ p₀ p₁).inter) :
    lebesgueInterToLp le_rfl h₁ x = (lebesgue 𝕜 E μ p₀ p₁).interFst x := by
  rw [interFst_apply]
  exact Lp.ext (coeFn_lebesgueInterToLp le_rfl h₁ x)

/-- At the endpoint `p = p₁`, the inclusion `L^{p₀} ∩ L^{p₁} → Lᵖ` is the canonical one. -/
theorem lebesgueInterToLp_eq_interSnd (h₀ : p₀ ≤ p₁) (x : (lebesgue 𝕜 E μ p₀ p₁).inter) :
    lebesgueInterToLp h₀ le_rfl x = (lebesgue 𝕜 E μ p₀ p₁).interSnd x := by
  rw [interSnd_apply]
  exact Lp.ext ((coeFn_lebesgueInterToLp h₀ le_rfl x).trans (mem_lebesgue_inter_iff.1 x.property))

/-- At the endpoint `p = p₀`, the inclusion `Lᵖ → L^{p₀} + L^{p₁}` is the canonical one. -/
theorem lpToLebesgueSum_eq_fstToSum (h₁ : p₀ ≤ p₁) (f : Lp E p₀ μ) :
    lpToLebesgueSum le_rfl h₁ f = (lebesgue 𝕜 E μ p₀ p₁).fstToSum f :=
  sumSpace_ext _ (by simp)

/-- At the endpoint `p = p₁`, the inclusion `Lᵖ → L^{p₀} + L^{p₁}` is the canonical one. -/
theorem lpToLebesgueSum_eq_sndToSum (h₀ : p₀ ≤ p₁) (f : Lp E p₁ μ) :
    lpToLebesgueSum h₀ le_rfl f = (lebesgue 𝕜 E μ p₀ p₁).sndToSum f :=
  sumSpace_ext _ (by simp)

/-- The inclusions `L^{p₀} ∩ L^{p₁} → Lᵖ → L^{p₀} + L^{p₁}` compose to the canonical inclusion of
the intersection into the sum. -/
theorem lpToLebesgueSum_lebesgueInterToLp (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁)
    (x : (lebesgue 𝕜 E μ p₀ p₁).inter) :
    lpToLebesgueSum h₀ h₁ (lebesgueInterToLp h₀ h₁ x) =
      (lebesgue 𝕜 E μ p₀ p₁).fstToSum ((lebesgue 𝕜 E μ p₀ p₁).interFst x) :=
  sumSpace_ext _ (by simp)

end Intermediate

end TauCeti.CompatibleCouple
