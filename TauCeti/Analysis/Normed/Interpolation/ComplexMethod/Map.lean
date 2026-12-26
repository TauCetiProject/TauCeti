/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Analytic families, functoriality, and exact interpolation for the complex method

This file develops the functoriality and interpolation bounds for Calderón's complex interpolation
spaces `[X₀, X₁]_θ` (`TauCeti.CompatibleCouple.ComplexMethodSpace`), defined in
`TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic`:

* `CompatibleCouple.IsBoundedAnalyticFamily T T₀ T₁`: operators `T z : X₀ + X₁ → Y₀ + Y₁`,
  holomorphic in operator norm on the open strip, strongly continuous and uniformly bounded on the
  closed strip, which on the boundary lines restrict to strongly continuous, uniformly bounded
  families `T₀ t : X₀ → Y₀` and `T₁ t : X₁ → Y₁`. Such a family sends admissible functions `F` to
  admissible functions `z ↦ T z (F z)` (`IsBoundedAnalyticFamily.isStripFunction_apply`), and so
  induces `ComplexMethodSpace.analyticFamilyMap θ : [X₀, X₁]_θ → [Y₀, Y₁]_θ`, lying over `T θ`
  (`ComplexMethodSpace.toSum_analyticFamilyMap`). **Stein's interpolation theorem for families
  bounded on the sum spaces** (`ComplexMethodSpace.norm_analyticFamilyMap_le`): if
  `‖T₀ t x‖ ≤ M₀ ‖x‖` and `‖T₁ t x‖ ≤ M₁ ‖x‖` for all `t`, then
  `‖T θ u‖_θ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖u‖_θ` for `0 ≤ θ ≤ 1`. Stein's theorem in general allows
  operators `T z` defined only on a dense subspace of the intersection, such as Bessel potentials of
  varying order. By the density of intersection-valued admissible functions (Bergh–Löfström,
  Lemma 4.2.3), that form reduces to elementary admissible functions; it is carried out for the
  Bessel potentials in `TauCeti.CompatibleCouple.exists_besselPotentialSpace_complexMethod_map`
  through `TauCeti.CompatibleCouple.ComplexMethodSpace.exists_map_of_forall_elementaryStripTraces`.
  Finite combinations `z ↦ ∑ i ∈ s, φ i z • K i` of maps of sum spaces restricting to the
  endpoints, with entire coefficients bounded on the closed strip, are bounded analytic families
  (`IsBoundedAnalyticFamily.sum_smul`); in particular so are the families
  `z ↦ (λ ↦ λ ∑ i ∈ s, φ i z • x i)` out of the trivial couple `(ℂ, ℂ)` through elements `x i` of
  the intersection (`isBoundedAnalyticFamily_toSpanSingletonFamily`). Stein's theorem for these
  families, applied to `1 ∈ [ℂ, ℂ]_θ`, puts `∑ i ∈ s, φ i θ • x i` in `[X₀, X₁]_θ` with norm at most
  `M₀ ^ (1 - θ) * M₁ ^ θ` when the boundary values are bounded by `M₀` and `M₁`
  (`ComplexMethodSpace.exists_toSum_eq_sum_smul_and_norm_le_rpow_mul_rpow`), in particular with
  norm at most `N` when they are bounded by `N ^ (1 + (j - θ) k)` on the lines `re z = j`
  (`ComplexMethodSpace.exists_toSum_eq_sum_smul_and_norm_le`).
* `ComplexMethodSpace.map`: the constant families (`IsBoundedAnalyticFamily.const`). Continuous
  linear maps `T₀ : X₀ → Y₀`, `T₁ : X₁ → Y₁` that agree on the intersection, with norms at most
  `M₀, M₁ ≥ 0`, induce a map `[X₀, X₁]_θ → [Y₀, Y₁]_θ` of norm at most `M₀ ^ (1 - θ) * M₁ ^ θ`
  (`ComplexMethodSpace.norm_map_le`), in particular of norm at most
  `‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ` (`ComplexMethodSpace.opNorm_map_le_opNorm`). The construction
  preserves identities and composition (`ComplexMethodSpace.map_id`, `ComplexMethodSpace.map_comp`)
  and commutes with the inclusions of the intersections (`ComplexMethodSpace.map_ofInter`). Thus
  the complex method is an exact interpolation functor of exponent `θ`. Endpoint contractions
  induce a contraction (`ComplexMethodSpace.norm_map_le_of_norm_le`).
  Compatible endpoint maps also preserve bounded-boundary strip functions
  (`IsBoundedStripFunction.map`).
* Log-convexity and endpoint norms on the intersection:
  `‖x‖_θ ≤ ‖x‖_{X₀}^{1 - θ} ‖x‖_{X₁}^θ` (`ComplexMethodSpace.norm_ofInter_le_rpow_mul_rpow`),
  and on `X₀ ∩ X₁` the interpolation norm at `θ = 0` or `1` equals `‖x‖_{X₀}` or `‖x‖_{X₁}`
  (`ComplexMethodSpace.norm_ofInter_zero`, `ComplexMethodSpace.norm_ofInter_one`).
* Retracts: if `P₀ ∘ I₀ = id` and `P₁ ∘ I₁ = id` for maps of couples `(I₀, I₁)` from `(X₀, X₁)`
  to `(Y₀, Y₁)` and `(P₀, P₁)` back, the induced map of `P` is a left inverse of that of `I`
  (`ComplexMethodSpace.leftInverse_map`), so the norms of `u` and `I u` are equivalent
  (`ComplexMethodSpace.norm_le_mul_norm_map_of_leftInverse`). An element `u` of the sum space lies
  in `[X₀, X₁]_θ` exactly when `I u` lies in `[Y₀, Y₁]_θ`
  (`ComplexMethodSpace.range_toSum_eq_comap_of_leftInverse`), and `[X₀, X₁]_θ` is the image of
  `[Y₀, Y₁]_θ` under `P` (`ComplexMethodSpace.range_toSum_eq_map_of_leftInverse`).
* `ComplexMethodSpace.mapEquiv`: isomorphisms of the endpoints that, as do their inverses, agree on
  the intersections induce an isomorphism of the complex interpolation spaces, isometric when the
  endpoint isomorphisms are (`ComplexMethodSpace.norm_mapEquiv`).

## References

* A.-P. Calderón, *Intermediate spaces and interpolation, the complex method*, Studia Math. 24
  (1964), 113–190.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §4.1 (Theorem 4.1.2) and, for retracts, §6.4 (Theorem 6.4.2).
* E. M. Stein, *Interpolation of linear operators*, Trans. Amer. Math. Soc. 83 (1956), 482–492:
  interpolation of analytic families of operators.
-/

public noncomputable section

open Complex Complex.HadamardThreeLines Filter Set Topology
open scoped BoundedContinuousFunction ZeroAtInfty

namespace TauCeti

open Complex.HadamardThreeLines

namespace CompatibleCouple

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V}

/-! ### Analytic families of operators and exact interpolation -/

section AnalyticFamily

variable {Y₀ Y₁ W : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [NormedAddCommGroup Y₁]
  [NormedSpace ℂ Y₁] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W]
  [T1Space W] {D : CompatibleCouple ℂ Y₀ Y₁ W}

/-- Compatible continuous linear endpoint maps send bounded-boundary strip functions to
bounded-boundary strip functions, with boundary traces obtained by postcomposition. -/
theorem IsBoundedStripFunction.map {F : ℂ → C.SumSpace} {g : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)}
    (hF : C.IsBoundedStripFunction F g) (T₀ : X₀ →L[ℂ] Y₀) (T₁ : X₁ →L[ℂ] Y₁)
    (h : ∀ x : C.inter, D.fstToSum (T₀ (C.interFst x)) = D.sndToSum (T₁ (C.interSnd x))) :
    D.IsBoundedStripFunction
      (fun z => C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h (F z))
      (T₀.compLeftContinuousBounded ℝ g.1, T₁.compLeftContinuousBounded ℝ g.2) :=
  ⟨(C.sumLift _ _ h).differentiable.comp_diffContOnCl hF.diffContOnCl,
    by simpa only [image_image] using
      (C.sumLift _ _ h).lipschitzWith.isBounded_image hF.isBounded,
    fun t => by
      rw [hF.apply_mul_I, ContinuousLinearMap.compLeftContinuousBounded_apply]
      exact C.sumLift_fstToSum _ _ h _,
    fun t => by
      rw [hF.apply_one_add_mul_I, ContinuousLinearMap.compLeftContinuousBounded_apply]
      exact C.sumLift_sndToSum _ _ h _⟩

/-- `T` is a *bounded analytic family* of operators from the couple `(X₀, X₁)` to the couple
`(Y₀, Y₁)`, with boundary operators `T₀ t : X₀ → Y₀` and `T₁ t : X₁ → Y₁`. The operators
`T z : X₀ + X₁ → Y₀ + Y₁` of the sum spaces depend holomorphically on `z` in operator norm on the
open strip `0 < re z < 1`, and strongly continuously on the closed strip, where they are
uniformly bounded. On the boundary lines they restrict to the endpoints:
`T (t * I)` maps `X₀` to `Y₀` as `T₀ t`, and `T (1 + t * I)` maps `X₁` to `Y₁` as `T₁ t`. The
boundary operators are strongly continuous and uniformly bounded in `t`.

Only strong continuity is required up to the boundary: on `L²`, the multiplication operators by
the imaginary powers `(1 + ‖ξ‖²) ^ (i t)` are strongly continuous in `t` but not continuous in
operator norm. A family whose norms grow on the
boundary lines can often be made bounded by multiplying it by a Gaussian factor
`exp (δ (z - θ) ^ 2)`.

Every `T z` must be bounded on the whole sum space `X₀ + X₁`. This excludes families that lose
regularity in the interior of the strip, such as `z ↦ J ^ ((1 - z) s₀ + z s₁)` from
`(H^(s₀,p), H^(s₁,p))` to `(L^p, L^p)` for `s₀ ≠ s₁`, where `J` is the Bessel potential; those
are only defined on the intersection, and interpolating them needs the density of
intersection-valued admissible functions (Bergh–Löfström, Lemma 4.2.3); see
`TauCeti.CompatibleCouple.ComplexMethodSpace.exists_map_of_forall_elementaryStripTraces` and its
application `TauCeti.CompatibleCouple.exists_besselPotentialSpace_complexMethod_map`. -/
structure IsBoundedAnalyticFamily (T : ℂ → C.SumSpace →L[ℂ] D.SumSpace) (T₀ : ℝ → X₀ →L[ℂ] Y₀)
    (T₁ : ℝ → X₁ →L[ℂ] Y₁) : Prop where
  /-- `T` is holomorphic in operator norm on the open strip. -/
  differentiableOn : DifferentiableOn ℂ T (verticalStrip 0 1)
  /-- `T` is strongly continuous on the closed strip. -/
  continuousOn_apply (x : C.SumSpace) : ContinuousOn (fun z => T z x) (verticalClosedStrip 0 1)
  /-- `T` is uniformly bounded on the closed strip. -/
  exists_norm_le : ∃ M, ∀ z ∈ verticalClosedStrip 0 1, ‖T z‖ ≤ M
  /-- The boundary operators `T₀ t` are strongly continuous in `t`. -/
  continuous_fst (x : X₀) : Continuous fun t => T₀ t x
  /-- The boundary operators `T₁ t` are strongly continuous in `t`. -/
  continuous_snd (x : X₁) : Continuous fun t => T₁ t x
  /-- The boundary operators `T₀ t` are uniformly bounded. -/
  exists_norm_fst_le : ∃ M, ∀ t, ‖T₀ t‖ ≤ M
  /-- The boundary operators `T₁ t` are uniformly bounded. -/
  exists_norm_snd_le : ∃ M, ∀ t, ‖T₁ t‖ ≤ M
  /-- On the line `re z = 0`, `T` maps `X₀` to `Y₀` as `T₀ t`. -/
  apply_mul_I (t : ℝ) (x : X₀) : T (t * I) (C.fstToSum x) = D.fstToSum (T₀ t x)
  /-- On the line `re z = 1`, `T` maps `X₁` to `Y₁` as `T₁ t`. -/
  apply_one_add_mul_I (t : ℝ) (x : X₁) : T (1 + t * I) (C.sndToSum x) = D.sndToSum (T₁ t x)

namespace IsBoundedAnalyticFamily

omit [T1Space V] [T1Space W] in
/-- **Constant families.** Continuous linear maps `T₀ : X₀ → Y₀` and `T₁ : X₁ → Y₁` that agree on
the intersection form a constant bounded analytic family, through the induced map
`x₀ + x₁ ↦ T₀ x₀ + T₁ x₁` of sum spaces. Its interpolated map is `ComplexMethodSpace.map`. -/
theorem const (T₀ : X₀ →L[ℂ] Y₀) (T₁ : X₁ →L[ℂ] Y₁)
    (h : ∀ x : C.inter, D.fstToSum (T₀ (C.interFst x)) = D.sndToSum (T₁ (C.interSnd x))) :
    IsBoundedAnalyticFamily (fun _ => C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h)
      (fun _ => T₀) (fun _ => T₁) where
  differentiableOn := differentiableOn_const _
  continuousOn_apply _ := continuousOn_const
  exists_norm_le := ⟨_, fun _ _ => le_rfl⟩
  continuous_fst _ := continuous_const
  continuous_snd _ := continuous_const
  exists_norm_fst_le := ⟨_, fun _ => le_rfl⟩
  exists_norm_snd_le := ⟨_, fun _ => le_rfl⟩
  apply_mul_I _ := C.sumLift_fstToSum _ _ h
  apply_one_add_mul_I _ := C.sumLift_sndToSum _ _ h

variable {T : ℂ → C.SumSpace →L[ℂ] D.SumSpace} {T₀ : ℝ → X₀ →L[ℂ] Y₀}
  {T₁ : ℝ → X₁ →L[ℂ] Y₁}

omit [T1Space V] [T1Space W] in
/-- **Finite combinations with entire coefficients.** Maps `K i : X₀ + X₁ → Y₀ + Y₁` of sum spaces
restricting to `K₀ i : X₀ → Y₀` and `K₁ i : X₁ → Y₁`, combined with entire coefficients `φ i`
bounded on the closed strip, form the bounded analytic family `z ↦ ∑ i ∈ s, φ i z • K i`, with
boundary operators `t ↦ ∑ i ∈ s, φ i (t * I) • K₀ i` and `t ↦ ∑ i ∈ s, φ i (1 + t * I) • K₁ i`. -/
theorem sum_smul {ι : Type*} (s : Finset ι) {φ : ι → ℂ → ℂ} (hφ : ∀ i, Differentiable ℂ (φ i))
    (hb : ∀ i, ∃ M, ∀ z ∈ verticalClosedStrip 0 1, ‖φ i z‖ ≤ M)
    (K : ι → C.SumSpace →L[ℂ] D.SumSpace) (K₀ : ι → X₀ →L[ℂ] Y₀) (K₁ : ι → X₁ →L[ℂ] Y₁)
    (h₀ : ∀ i x, K i (C.fstToSum x) = D.fstToSum (K₀ i x))
    (h₁ : ∀ i x, K i (C.sndToSum x) = D.sndToSum (K₁ i x)) :
    IsBoundedAnalyticFamily (fun z => ∑ i ∈ s, φ i z • K i)
      (fun t => ∑ i ∈ s, φ i (t * I) • K₀ i) (fun t => ∑ i ∈ s, φ i (1 + t * I) • K₁ i) := by
  choose M hM using hb
  -- the family is the image of the entire map `z ↦ (φ i z)ᵢ` under a continuous linear map
  have hdiff : Differentiable ℂ fun z => ∑ i ∈ s, φ i z • K i := by
    have h := (∑ i : s, (ContinuousLinearMap.proj i : (s → ℂ) →L[ℂ] ℂ).smulRight
      (K i)).differentiable.comp (differentiable_pi.2 fun i : s => hφ i)
    convert h using 1
    funext z
    simpa using (Finset.sum_coe_sort s fun i => φ i z • K i).symm
  have hline (j : ℂ) (i : ι) : Continuous fun t : ℝ => φ i (j + t * I) :=
    (hφ i).continuous.comp (by fun_prop)
  refine
    { differentiableOn := hdiff.differentiableOn
      continuousOn_apply := fun x => (hdiff.continuous.clm_apply continuous_const).continuousOn
      exists_norm_le :=
        ⟨_, fun z hz => ContinuousLinearMap.norm_sum_smul_le s K fun i => hM i z hz⟩
      continuous_fst := fun x => ?_
      continuous_snd := fun x => ?_
      exists_norm_fst_le :=
        ⟨_, fun t => ContinuousLinearMap.norm_sum_smul_le s K₀ fun i => hM i (t * I) (by simp)⟩
      exists_norm_snd_le :=
        ⟨_, fun t =>
          ContinuousLinearMap.norm_sum_smul_le s K₁ fun i => hM i (1 + t * I) (by simp)⟩
      apply_mul_I := fun t x => by simp [h₀]
      apply_one_add_mul_I := fun t x => by simp [h₁] }
  · simpa using continuous_finsetSum s fun i _ =>
      (hline 0 i).smul (continuous_const : Continuous fun _ : ℝ => K₀ i x)
  · simpa using continuous_finsetSum s fun i _ =>
      (hline 1 i).smul (continuous_const : Continuous fun _ : ℝ => K₁ i x)

/-- The action of the boundary operators of a bounded analytic family on boundary traces,
`(g₀, g₁) ↦ (t ↦ T₀ t (g₀ t), t ↦ T₁ t (g₁ t))`. -/
def boundaryMap (hT : IsBoundedAnalyticFamily T T₀ T₁) :
    C₀(ℝ, X₀) × C₀(ℝ, X₁) →L[ℂ] C₀(ℝ, Y₀) × C₀(ℝ, Y₁) :=
  (ZeroAtInftyContinuousMap.compLeftFamily T₀ hT.continuous_fst
      (hT.exists_norm_fst_le.imp fun _ hM t => (T₀ t).le_of_opNorm_le (hM t))).prodMap
    (ZeroAtInftyContinuousMap.compLeftFamily T₁ hT.continuous_snd
      (hT.exists_norm_snd_le.imp fun _ hM t => (T₁ t).le_of_opNorm_le (hM t)))

omit [T1Space V] [T1Space W] in
@[simp]
theorem boundaryMap_apply_fst (hT : IsBoundedAnalyticFamily T T₀ T₁)
    (g : C₀(ℝ, X₀) × C₀(ℝ, X₁)) (t : ℝ) : (hT.boundaryMap g).1 t = T₀ t (g.1 t) :=
  ZeroAtInftyContinuousMap.compLeftFamily_apply _ _ _ _ _

omit [T1Space V] [T1Space W] in
@[simp]
theorem boundaryMap_apply_snd (hT : IsBoundedAnalyticFamily T T₀ T₁)
    (g : C₀(ℝ, X₀) × C₀(ℝ, X₁)) (t : ℝ) : (hT.boundaryMap g).2 t = T₁ t (g.2 t) :=
  ZeroAtInftyContinuousMap.compLeftFamily_apply _ _ _ _ _

omit [T1Space V] [T1Space W] in
/-- If the boundary operators `T₀ t` and `T₁ t` are bounded by `M₀` and `M₁`, their action on
boundary traces is bounded by `max M₀ M₁`. -/
theorem norm_boundaryMap_apply_le (hT : IsBoundedAnalyticFamily T T₀ T₁) {M₀ M₁ : ℝ}
    (h₀ : ∀ t x, ‖T₀ t x‖ ≤ M₀ * ‖x‖) (h₁ : ∀ t x, ‖T₁ t x‖ ≤ M₁ * ‖x‖)
    (g : C₀(ℝ, X₀) × C₀(ℝ, X₁)) : ‖hT.boundaryMap g‖ ≤ max M₀ M₁ * ‖g‖ := by
  have ha : ‖(hT.boundaryMap g).1‖ ≤ M₀ * ‖g.1‖ :=
    ZeroAtInftyContinuousMap.norm_compLeftFamily_apply_le _ _ _ h₀ g.1
  have hb : ‖(hT.boundaryMap g).2‖ ≤ M₁ * ‖g.2‖ :=
    ZeroAtInftyContinuousMap.norm_compLeftFamily_apply_le _ _ _ h₁ g.2
  rcases le_or_gt 0 (max M₀ M₁) with hM | hM
  · exact norm_prod_le_iff.2
      ⟨ha.trans (mul_le_mul (le_max_left _ _) (norm_fst_le g) (norm_nonneg _) hM),
        hb.trans (mul_le_mul (le_max_right _ _) (norm_snd_le g) (norm_nonneg _) hM)⟩
  · -- negative bounds force both endpoints, hence `g`, to vanish
    obtain ⟨hM₀, hM₁⟩ := max_lt_iff.1 hM
    have ha₀ := norm_nonneg (hT.boundaryMap g).1
    have hb₀ := norm_nonneg (hT.boundaryMap g).2
    have hg : ‖g‖ = 0 := le_antisymm (norm_prod_le_iff.2
      ⟨by nlinarith [norm_nonneg g.1], by nlinarith [norm_nonneg g.2]⟩) (norm_nonneg _)
    rw [hg, mul_zero]
    exact norm_prod_le_iff.2 ⟨ha.trans (by nlinarith [norm_nonneg g.1, norm_fst_le g]),
      hb.trans (by nlinarith [norm_nonneg g.2, norm_snd_le g])⟩

/-- **Bounded analytic families preserve admissible functions.** If `F` is admissible with
boundary traces `g = (g₀, g₁)`, then `z ↦ T z (F z)` is admissible, with boundary traces
`t ↦ T₀ t (g₀ t)` and `t ↦ T₁ t (g₁ t)`. -/
theorem isStripFunction_apply (hT : IsBoundedAnalyticFamily T T₀ T₁) {F : ℂ → C.SumSpace}
    {g : C₀(ℝ, X₀) × C₀(ℝ, X₁)} (hF : C.IsStripFunction F g) :
    D.IsStripFunction (fun z => T z (F z)) (hT.boundaryMap g) := by
  obtain ⟨M, hM⟩ := hT.exists_norm_le
  obtain ⟨N, hN⟩ := hF.exists_norm_le
  have hsub := closure_verticalStrip_subset 0 1
  refine ⟨⟨hT.differentiableOn.clm_apply hF.diffContOnCl.differentiableOn,
    AddMonoidHomClass.continuousOn_apply_of_bound
      (fun x => (hT.continuousOn_apply x).mono hsub)
      (fun z hz => (T z).le_of_opNorm_le (hM z (hsub hz))) hF.diffContOnCl.continuousOn⟩, ?_,
    fun t => by simp [hF.apply_mul_I, hT.apply_mul_I],
    fun t => by simp [hF.apply_one_add_mul_I, hT.apply_one_add_mul_I]⟩
  refine isBounded_iff_forall_norm_le.2 ⟨M * N, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (T z).le_of_opNorm_le_of_le (hM z hz) (hN z hz)

/-- The map of admissible boundary traces induced by a bounded analytic family: on admissible
functions it is `F ↦ (z ↦ T z (F z))` (`IsBoundedAnalyticFamily.isStripFunction_stripTracesMap`). -/
def stripTracesMap (hT : IsBoundedAnalyticFamily T T₀ T₁) : C.stripTraces →L[ℂ] D.stripTraces :=
  (hT.boundaryMap.comp C.stripTraces.subtypeL).codRestrict D.stripTraces fun g =>
    mem_stripTraces_iff.2 ⟨_, hT.isStripFunction_apply (C.isStripFunction_stripFunction g)⟩

@[simp]
theorem coe_stripTracesMap (hT : IsBoundedAnalyticFamily T T₀ T₁) (g : C.stripTraces) :
    (hT.stripTracesMap g : C₀(ℝ, Y₀) × C₀(ℝ, Y₁)) = hT.boundaryMap g :=
  (rfl)

theorem isStripFunction_stripTracesMap (hT : IsBoundedAnalyticFamily T T₀ T₁)
    (g : C.stripTraces) :
    D.IsStripFunction (fun z => T z (C.stripFunction g z)) (hT.stripTracesMap g) :=
  hT.isStripFunction_apply (C.isStripFunction_stripFunction g)

/-- Evaluation at `z` intertwines the map of boundary traces with `T z`. -/
theorem stripEval_stripTracesMap (hT : IsBoundedAnalyticFamily T T₀ T₁) (z : ℂ)
    (g : C.stripTraces) : D.stripEval z (hT.stripTracesMap g) = T z (C.stripEval z g) := by
  by_cases hz : z ∈ verticalClosedStrip 0 1
  · rw [stripEval_apply, stripFunction_eq (hT.isStripFunction_stripTracesMap g) hz,
      stripEval_apply]
  · simp [D.stripEval_eq_zero hz, C.stripEval_eq_zero hz]

end IsBoundedAnalyticFamily

section ToSpanSingletonFamily

variable (C) {ι : Type*} (S : Finset ι) (φ : ι → ℂ → ℂ) (x : ι → C.inter)

/-- The family `z ↦ (λ ↦ λ ∑ i ∈ S, φ i z • x i)` of operators from the trivial couple `(ℂ, ℂ)` to
`C`, for elements `x i` of the intersection. With entire coefficients `φ i` bounded on the closed
strip it is a bounded analytic family
(`TauCeti.CompatibleCouple.isBoundedAnalyticFamily_toSpanSingletonFamily`). -/
def toSpanSingletonFamily (z : ℂ) : (refl ℂ ℂ).SumSpace →L[ℂ] C.SumSpace :=
  (refl ℂ ℂ).sumSpaceEmbed.smulRight (∑ i ∈ S, φ i z • C.fstToSum (C.interFst (x i)))

omit [T1Space V] in
@[simp]
theorem toSpanSingletonFamily_apply (z : ℂ) (u : (refl ℂ ℂ).SumSpace) :
    toSpanSingletonFamily C S φ x z u =
      (refl ℂ ℂ).sumSpaceEmbed u • ∑ i ∈ S, φ i z • C.fstToSum (C.interFst (x i)) :=
  (rfl)

omit [T1Space V] in
theorem toSpanSingletonFamily_apply_fstToSum (z c : ℂ) :
    toSpanSingletonFamily C S φ x z ((refl ℂ ℂ).fstToSum c) =
      c • ∑ i ∈ S, φ i z • C.fstToSum (C.interFst (x i)) := by
  simp

omit [T1Space V] in
theorem toSpanSingletonFamily_apply_sndToSum (z c : ℂ) :
    toSpanSingletonFamily C S φ x z ((refl ℂ ℂ).sndToSum c) =
      c • ∑ i ∈ S, φ i z • C.fstToSum (C.interFst (x i)) := by
  simp

omit [T1Space V] in
/-- If the coefficients `φ i` are entire and bounded on the closed strip, `toSpanSingletonFamily`
is a bounded analytic family, with boundary operators `λ ↦ λ ∑ i ∈ S, φ i (i t) • x i` into `X₀`
and `λ ↦ λ ∑ i ∈ S, φ i (1 + i t) • x i` into `X₁`. -/
theorem isBoundedAnalyticFamily_toSpanSingletonFamily (hφ : ∀ i, Differentiable ℂ (φ i))
    (hb : ∀ i, ∃ K, ∀ z ∈ verticalClosedStrip 0 1, ‖φ i z‖ ≤ K) :
    IsBoundedAnalyticFamily (toSpanSingletonFamily C S φ x)
      (fun t => ContinuousLinearMap.toSpanSingleton ℂ
        (∑ i ∈ S, φ i (t * I) • C.interFst (x i)))
      (fun t => ContinuousLinearMap.toSpanSingleton ℂ
        (∑ i ∈ S, φ i (1 + t * I) • C.interSnd (x i))) := by
  -- the operators `λ ↦ λ x i` combined with the coefficients `φ i`
  have h := IsBoundedAnalyticFamily.sum_smul S hφ hb
    (fun i => (refl ℂ ℂ).sumSpaceEmbed.smulRight (C.fstToSum (C.interFst (x i))))
    (fun i => ContinuousLinearMap.toSpanSingleton ℂ (C.interFst (x i)))
    (fun i => ContinuousLinearMap.toSpanSingleton ℂ (C.interSnd (x i)))
    (fun i c => by simp [sumSpaceEmbed_fstToSum])
    (fun i c => by
      simp only [ContinuousLinearMap.smulRight_apply, sumSpaceEmbed_sndToSum,
        ContinuousLinearMap.toSpanSingleton_apply, map_smul, fstToSum_interFst]
      simp)
  convert h using 1 <;> funext z <;> ext <;> simp [toSpanSingletonFamily, Finset.smul_sum]

end ToSpanSingletonFamily

namespace ComplexMethodSpace

variable {θ : ℝ} {T : ℂ → C.SumSpace →L[ℂ] D.SumSpace} {T₀ : ℝ → X₀ →L[ℂ] Y₀}
  {T₁ : ℝ → X₁ →L[ℂ] Y₁}

variable (θ) in
/-- The map `[X₀, X₁]_θ → [Y₀, Y₁]_θ` induced by a bounded analytic family `T`. It lies over
`T θ` on the sum spaces (`ComplexMethodSpace.toSum_analyticFamilyMap`), and its norm is at most
`M₀ ^ (1 - θ) * M₁ ^ θ` when `M₀`, `M₁` bound the boundary operators
(`ComplexMethodSpace.norm_analyticFamilyMap_le`). -/
def analyticFamilyMap (hT : IsBoundedAnalyticFamily T T₀ T₁) :
    C.ComplexMethodSpace θ →L[ℂ] D.ComplexMethodSpace θ :=
  lift ((mk θ).comp hT.stripTracesMap) fun g hg => by
    rw [ContinuousLinearMap.comp_apply, ← map_zero (mk (C := D) θ), mk_eq_mk_iff,
      hT.stripEval_stripTracesMap, hg, map_zero, map_zero]

@[simp]
theorem analyticFamilyMap_mk (hT : IsBoundedAnalyticFamily T T₀ T₁) (g : C.stripTraces) :
    analyticFamilyMap θ hT (mk θ g) = mk θ (hT.stripTracesMap g) :=
  lift_mk _ _ g

/-- The map induced by a bounded analytic family `T` lies over `T θ`. -/
@[simp]
theorem toSum_analyticFamilyMap (hT : IsBoundedAnalyticFamily T T₀ T₁)
    (u : C.ComplexMethodSpace θ) :
    toSum (analyticFamilyMap θ hT u) = T θ (toSum u) := by
  obtain ⟨g, rfl⟩ := mk_surjective u
  rw [analyticFamilyMap_mk, toSum_mk, toSum_mk, hT.stripEval_stripTracesMap]

@[simp] theorem toFst_analyticFamilyMap (hT : IsBoundedAnalyticFamily T T₀ T₁)
    (u : C.ComplexMethodSpace 0) : toFst (analyticFamilyMap 0 hT u) = T₀ 0 (toFst u) := by
  obtain ⟨g, rfl⟩ := mk_surjective u; simp

@[simp] theorem toSnd_analyticFamilyMap (hT : IsBoundedAnalyticFamily T T₀ T₁)
    (u : C.ComplexMethodSpace 1) : toSnd (analyticFamilyMap 1 hT u) = T₁ 0 (toSnd u) := by
  obtain ⟨g, rfl⟩ := mk_surjective u; simp

/-- The image of an admissible function under a bounded analytic family scaled by
`scaleFactor M₀ M₁` has boundary traces of norm at most those of the original one, so the class of
`scaleFactor M₀ M₁ θ • analyticFamilyMap θ hT u` has norm at most that of any representative of
`u`. -/
private theorem norm_scaleFactor_smul_analyticFamilyMap_mk_le
    (hT : IsBoundedAnalyticFamily T T₀ T₁) (hθ : θ ∈ Icc 0 1) {M₀ M₁ : ℝ} (hM₀ : 0 < M₀)
    (hM₁ : 0 < M₁) (h₀ : ∀ t x, ‖T₀ t x‖ ≤ M₀ * ‖x‖) (h₁ : ∀ t x, ‖T₁ t x‖ ≤ M₁ * ‖x‖)
    (g : C.stripTraces) :
    ‖scaleFactor M₀ M₁ θ • analyticFamilyMap θ hT (mk θ g)‖ ≤ ‖g‖ := by
  have hc := differentiable_scaleFactor M₀ M₁
  -- the boundary operators multiplied by `scaleFactor M₀ M₁` are contractions
  have hS₀ (t : ℝ) (x : X₀) : ‖(scaleFactor M₀ M₁ (t * I) • T₀ t) x‖ ≤ 1 * ‖x‖ := by
    rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, norm_scaleFactor_mul_I hM₀,
      inv_mul_le_iff₀ hM₀, one_mul]
    exact h₀ t x
  have hS₁ (t : ℝ) (x : X₁) : ‖(scaleFactor M₀ M₁ (1 + t * I) • T₁ t) x‖ ≤ 1 * ‖x‖ := by
    rw [FunLike.coe_smul, Pi.smul_apply, norm_smul,
      norm_scaleFactor_one_add_mul_I hM₁, inv_mul_le_iff₀ hM₁, one_mul]
    exact h₁ t x
  let G₀ := ZeroAtInftyContinuousMap.compLeftFamily
    (fun t : ℝ => scaleFactor M₀ M₁ (t * I) • T₀ t)
    (fun x => by simpa using (hc.continuous.comp (by fun_prop)).fun_smul (hT.continuous_fst x))
    ⟨1, hS₀⟩
  let G₁ := ZeroAtInftyContinuousMap.compLeftFamily
    (fun t : ℝ => scaleFactor M₀ M₁ (1 + t * I) • T₁ t)
    (fun x => by simpa using (hc.continuous.comp (by fun_prop)).fun_smul (hT.continuous_snd x))
    ⟨1, hS₁⟩
  have hg' := (hT.isStripFunction_apply (C.isStripFunction_stripFunction g)).smul
    hc.diffContOnCl (fun z hz => norm_scaleFactor_le hz) (g' := (G₀ (g : C₀(ℝ, X₀) × C₀(ℝ, X₁)).1,
      G₁ (g : C₀(ℝ, X₀) × C₀(ℝ, X₁)).2)) (fun t => by simp [G₀]) (fun t => by simp [G₁])
  refine (norm_le_of_toSum_eq hθ hg'
    (by rw [map_smul, toSum_analyticFamilyMap, toSum_mk, stripEval_apply])).trans
    (norm_prod_le_iff.2 ⟨?_, ?_⟩)
  · simpa using ((ZeroAtInftyContinuousMap.norm_compLeftFamily_apply_le _ _ _ hS₀ _).trans_eq
      (one_mul _)).trans (norm_fst_le (g : C₀(ℝ, X₀) × C₀(ℝ, X₁)))
  · simpa using ((ZeroAtInftyContinuousMap.norm_compLeftFamily_apply_le _ _ _ hS₁ _).trans_eq
      (one_mul _)).trans (norm_snd_le (g : C₀(ℝ, X₀) × C₀(ℝ, X₁)))

/-- `ComplexMethodSpace.norm_analyticFamilyMap_le` for strictly positive bounds. -/
private theorem norm_analyticFamilyMap_le_of_pos (hT : IsBoundedAnalyticFamily T T₀ T₁)
    (hθ : θ ∈ Icc 0 1) {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (h₀ : ∀ t x, ‖T₀ t x‖ ≤ M₀ * ‖x‖) (h₁ : ∀ t x, ‖T₁ t x‖ ≤ M₁ * ‖x‖)
    (u : C.ComplexMethodSpace θ) : ‖analyticFamilyMap θ hT u‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖u‖ := by
  set K := M₀ ^ (1 - θ) * M₁ ^ θ
  have hKpos : 0 < K := by positivity
  -- every representative `g` of `u` gives `‖analyticFamilyMap u‖ ≤ K * ‖g‖`
  refine (analyticFamilyMap θ hT).le_of_opNorm_le (opNorm_le_of_norm_apply_mk_le hKpos.le
    fun g => ?_) u
  calc ‖analyticFamilyMap θ hT (mk θ g)‖
      = K * ‖scaleFactor M₀ M₁ θ • analyticFamilyMap θ hT (mk θ g)‖ := by
        rw [norm_smul, ← mul_assoc, mul_comm K, norm_scaleFactor_mul_rpow hM₀ hM₁, one_mul]
    _ ≤ K * ‖g‖ := mul_le_mul_of_nonneg_left
        (norm_scaleFactor_smul_analyticFamilyMap_mk_le hT hθ hM₀ hM₁ h₀ h₁ g) hKpos.le

/-- **Stein's interpolation theorem for bounded analytic families.** If the boundary operators of a
bounded analytic family `T` satisfy `‖T₀ t x‖ ≤ M₀ ‖x‖` and `‖T₁ t x‖ ≤ M₁ ‖x‖` with
`M₀, M₁ ≥ 0`, then `T θ` maps `[X₀, X₁]_θ` to `[Y₀, Y₁]_θ` with
`‖T θ u‖_θ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖u‖_θ` for `0 ≤ θ ≤ 1`. -/
theorem norm_analyticFamilyMap_le (hT : IsBoundedAnalyticFamily T T₀ T₁) (hθ : θ ∈ Icc 0 1)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (h₀ : ∀ t x, ‖T₀ t x‖ ≤ M₀ * ‖x‖)
    (h₁ : ∀ t x, ‖T₁ t x‖ ≤ M₁ * ‖x‖) (u : C.ComplexMethodSpace θ) :
    ‖analyticFamilyMap θ hT u‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖u‖ :=
  -- apply the bound for the positive constants `M₀ + ε`, `M₁ + ε` and let `ε → 0`
  le_rpow_mul_rpow_mul_of_forall_pos hθ fun _ hε =>
    norm_analyticFamilyMap_le_of_pos hT hθ (by positivity) (by positivity)
      (fun t x => (h₀ t x).trans (by gcongr; linarith))
      (fun t x => (h₁ t x).trans (by gcongr; linarith)) u

/-- The operator norm form of `ComplexMethodSpace.norm_analyticFamilyMap_le`. -/
theorem opNorm_analyticFamilyMap_le (hT : IsBoundedAnalyticFamily T T₀ T₁) (hθ : θ ∈ Icc 0 1)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (h₀ : ∀ t x, ‖T₀ t x‖ ≤ M₀ * ‖x‖)
    (h₁ : ∀ t x, ‖T₁ t x‖ ≤ M₁ * ‖x‖) :
    ‖analyticFamilyMap θ hT‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_analyticFamilyMap_le hT hθ hM₀ hM₁ h₀ h₁)

/-- **Stein's theorem for `toSpanSingletonFamily`.** Let `φ i` be entire and bounded on the closed
strip, and suppose that on the lines `re z = 0` and `re z = 1` the vectors `∑ i ∈ S, φ i z • x i`
have norms at most `M₀` in `X₀`, respectively `M₁` in `X₁`, where `M₀, M₁ ≥ 0`. Then
`∑ i ∈ S, φ i θ • x i` lies in `[X₀, X₁]_θ` with norm at most `M₀ ^ (1 - θ) * M₁ ^ θ`; it is the
image of `1 ∈ [ℂ, ℂ]_θ` under the family. -/
theorem exists_toSum_eq_sum_smul_and_norm_le_rpow_mul_rpow (hθ : θ ∈ Icc 0 1) {ι : Type*}
    (S : Finset ι) {φ : ι → ℂ → ℂ} (x : ι → C.inter) (hφ : ∀ i, Differentiable ℂ (φ i))
    (hb : ∀ i, ∃ K, ∀ z ∈ verticalClosedStrip 0 1, ‖φ i z‖ ≤ K) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀)
    (hM₁ : 0 ≤ M₁) (h₀ : ∀ t : ℝ, ‖∑ i ∈ S, φ i (t * I) • C.interFst (x i)‖ ≤ M₀)
    (h₁ : ∀ t : ℝ, ‖∑ i ∈ S, φ i (1 + t * I) • C.interSnd (x i)‖ ≤ M₁) :
    ∃ v : C.ComplexMethodSpace θ,
      toSum v = ∑ i ∈ S, φ i θ • C.fstToSum (C.interFst (x i)) ∧
        ‖v‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ := by
  have hT := isBoundedAnalyticFamily_toSpanSingletonFamily C S φ x hφ hb
  set one : (refl ℂ ℂ).inter := ⟨(1, 1), by simp [mem_inter_iff]⟩
  refine ⟨analyticFamilyMap θ hT (ofInter θ one), ?_, ?_⟩
  · have hone : (refl ℂ ℂ).interFst one = 1 := by rw [interFst_apply]
    rw [toSum_analyticFamilyMap, toSum_ofInter hθ, hone, toSpanSingletonFamily_apply_fstToSum,
      one_smul]
  refine (norm_analyticFamilyMap_le hT hθ hM₀ hM₁ (fun t c ↦ ?_) (fun t c ↦ ?_) _).trans ?_
  · rw [ContinuousLinearMap.toSpanSingleton_apply, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h₀ t) (norm_nonneg c)
  · rw [ContinuousLinearMap.toSpanSingleton_apply, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h₁ t) (norm_nonneg c)
  -- `‖1‖_θ ≤ 1`
  exact mul_le_of_le_one_right (by positivity) ((norm_ofInter_le hθ one).trans (by simp [one]))

/-- `ComplexMethodSpace.exists_toSum_eq_sum_smul_and_norm_le_rpow_mul_rpow` for boundary bounds
`N ^ r(z)` on the lines `re z = 0` and `re z = 1`, where `r(z) = 1 + (re z - θ) k` and `N ≥ 0`.
Then `∑ i ∈ S, φ i θ • x i` lies in `[X₀, X₁]_θ` with norm at most `N`, the average
`N ^ ((1 - θ) r(0) + θ r(1)) = N`. -/
theorem exists_toSum_eq_sum_smul_and_norm_le (hθ : θ ∈ Icc 0 1) {ι : Type*} (S : Finset ι)
    {φ : ι → ℂ → ℂ} (x : ι → C.inter) (hφ : ∀ i, Differentiable ℂ (φ i))
    (hb : ∀ i, ∃ K, ∀ z ∈ verticalClosedStrip 0 1, ‖φ i z‖ ≤ K) {N k : ℝ} (hN : 0 ≤ N)
    (h₀ : ∀ t : ℝ, ‖∑ i ∈ S, φ i (t * I) • C.interFst (x i)‖ ≤ N ^ (1 + (0 - θ) * k))
    (h₁ : ∀ t : ℝ, ‖∑ i ∈ S, φ i (1 + t * I) • C.interSnd (x i)‖ ≤ N ^ (1 + (1 - θ) * k)) :
    ∃ v : C.ComplexMethodSpace θ,
      toSum v = ∑ i ∈ S, φ i θ • C.fstToSum (C.interFst (x i)) ∧ ‖v‖ ≤ N := by
  obtain ⟨v, hv, hvN⟩ := exists_toSum_eq_sum_smul_and_norm_le_rpow_mul_rpow hθ S x hφ hb
    (by positivity) (by positivity) h₀ h₁
  -- the exponents average to `(1 - θ) r(0) + θ r(1) = 1`
  rw [Real.rpow_rpow_mul_rpow_rpow_of_add_eq hN one_ne_zero (by ring), Real.rpow_one] at hvN
  exact ⟨v, hv, hvN⟩

end ComplexMethodSpace

end AnalyticFamily

section Map

variable {Y₀ Y₁ W : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [NormedAddCommGroup Y₁]
  [NormedSpace ℂ Y₁] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W]
  [T1Space W] {D : CompatibleCouple ℂ Y₀ Y₁ W} {θ : ℝ}

variable (T₀ : X₀ →L[ℂ] Y₀) (T₁ : X₁ →L[ℂ] Y₁)
  (h : ∀ x : C.inter, D.fstToSum (T₀ (C.interFst x)) = D.sndToSum (T₁ (C.interSnd x)))

/-- The map of boundary traces `(g₀, g₁) ↦ (T₀ ∘ g₀, T₁ ∘ g₁)` induced by continuous linear maps
`T₀`, `T₁` of the endpoints that agree on the intersection: the map of traces of the constant
analytic family `IsBoundedAnalyticFamily.const T₀ T₁ h`. On admissible functions it is the
composition with the map `x₀ + x₁ ↦ T₀ x₀ + T₁ x₁` of sum spaces
(`CompatibleCouple.isStripFunction_stripTracesMap`). -/
def stripTracesMap : C.stripTraces →L[ℂ] D.stripTraces :=
  (IsBoundedAnalyticFamily.const T₀ T₁ h).stripTracesMap

/-- The map of traces of the constant family is `CompatibleCouple.stripTracesMap`. -/
@[simp]
theorem IsBoundedAnalyticFamily.stripTracesMap_const :
    (IsBoundedAnalyticFamily.const T₀ T₁ h).stripTracesMap =
      CompatibleCouple.stripTracesMap T₀ T₁ h :=
  (rfl)

@[simp]
theorem stripTracesMap_apply_fst (g : C.stripTraces) (t : ℝ) :
    (stripTracesMap T₀ T₁ h g : C₀(ℝ, Y₀) × C₀(ℝ, Y₁)).1 t =
      T₀ ((g : C₀(ℝ, X₀) × C₀(ℝ, X₁)).1 t) :=
  (IsBoundedAnalyticFamily.const T₀ T₁ h).boundaryMap_apply_fst _ _

@[simp]
theorem stripTracesMap_apply_snd (g : C.stripTraces) (t : ℝ) :
    (stripTracesMap T₀ T₁ h g : C₀(ℝ, Y₀) × C₀(ℝ, Y₁)).2 t =
      T₁ ((g : C₀(ℝ, X₀) × C₀(ℝ, X₁)).2 t) :=
  (IsBoundedAnalyticFamily.const T₀ T₁ h).boundaryMap_apply_snd _ _

theorem isStripFunction_stripTracesMap (g : C.stripTraces) :
    D.IsStripFunction
      (fun z => C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h (C.stripFunction g z))
      (stripTracesMap T₀ T₁ h g) :=
  (IsBoundedAnalyticFamily.const T₀ T₁ h).isStripFunction_stripTracesMap g

theorem stripTracesMap_id
    (h : ∀ x : C.inter, C.fstToSum (ContinuousLinearMap.id ℂ X₀ (C.interFst x)) =
      C.sndToSum (ContinuousLinearMap.id ℂ X₁ (C.interSnd x))) :
    stripTracesMap (ContinuousLinearMap.id ℂ X₀) (ContinuousLinearMap.id ℂ X₁) h =
      ContinuousLinearMap.id ℂ C.stripTraces :=
  ContinuousLinearMap.ext fun _ => Subtype.ext <| Prod.ext
    (ZeroAtInftyContinuousMap.ext fun _ => by simp) (ZeroAtInftyContinuousMap.ext fun _ => by simp)

section Comp

variable {Z₀ Z₁ U : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℂ Z₀] [NormedAddCommGroup Z₁]
  [NormedSpace ℂ Z₁] [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [ContinuousAdd U]
  [T1Space U] {E : CompatibleCouple ℂ Z₀ Z₁ U} (S₀ : Y₀ →L[ℂ] Z₀) (S₁ : Y₁ →L[ℂ] Z₁)
  (hS : ∀ x : D.inter, E.fstToSum (S₀ (D.interFst x)) = E.sndToSum (S₁ (D.interSnd x)))
  (hST : ∀ x : C.inter,
    E.fstToSum (S₀.comp T₀ (C.interFst x)) = E.sndToSum (S₁.comp T₁ (C.interSnd x)))

theorem stripTracesMap_comp :
    stripTracesMap (S₀.comp T₀) (S₁.comp T₁) hST =
      (stripTracesMap S₀ S₁ hS).comp (stripTracesMap T₀ T₁ h) :=
  ContinuousLinearMap.ext fun _ => Subtype.ext <| Prod.ext
    (ZeroAtInftyContinuousMap.ext fun _ => by simp) (ZeroAtInftyContinuousMap.ext fun _ => by simp)

end Comp

/-- Evaluation commutes with the map of boundary traces. -/
theorem stripEval_stripTracesMap (z : ℂ) (g : C.stripTraces) :
    D.stripEval z (stripTracesMap T₀ T₁ h g) =
      C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h (C.stripEval z g) :=
  (IsBoundedAnalyticFamily.const T₀ T₁ h).stripEval_stripTracesMap z g

namespace ComplexMethodSpace

variable (θ) in
/-- The map `[X₀, X₁]_θ → [Y₀, Y₁]_θ` induced by continuous linear maps `T₀ : X₀ → Y₀`,
`T₁ : X₁ → Y₁` that agree on the intersection. It lies over the map
`x₀ + x₁ ↦ T₀ x₀ + T₁ x₁` of sum spaces (`ComplexMethodSpace.toSum_map`), and its norm is at most
`M₀ ^ (1 - θ) * M₁ ^ θ` when `M₀`, `M₁` bound `T₀`, `T₁` (`ComplexMethodSpace.norm_map_le`).
It is the map induced by the constant analytic family `IsBoundedAnalyticFamily.const T₀ T₁ h`
(`ComplexMethodSpace.analyticFamilyMap_const`). -/
def map : C.ComplexMethodSpace θ →L[ℂ] D.ComplexMethodSpace θ :=
  analyticFamilyMap θ (IsBoundedAnalyticFamily.const T₀ T₁ h)

/-- The map induced by a constant analytic family is `ComplexMethodSpace.map`. -/
@[simp]
theorem analyticFamilyMap_const :
    analyticFamilyMap θ (IsBoundedAnalyticFamily.const T₀ T₁ h) = map θ T₀ T₁ h :=
  (rfl)

@[simp]
theorem map_mk (g : C.stripTraces) :
    map θ T₀ T₁ h (mk θ g) = mk θ (stripTracesMap T₀ T₁ h g) :=
  analyticFamilyMap_mk _ g

/-- The induced map lies over the map `x₀ + x₁ ↦ T₀ x₀ + T₁ x₁` of sum spaces. -/
@[simp]
theorem toSum_map (u : C.ComplexMethodSpace θ) :
    toSum (map θ T₀ T₁ h u) = C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h (toSum u) := by
  obtain ⟨g, rfl⟩ := mk_surjective u
  rw [map_mk, toSum_mk, toSum_mk, stripEval_stripTracesMap]

@[simp] theorem toFst_map (u : C.ComplexMethodSpace 0) : toFst (map 0 T₀ T₁ h u) = T₀ (toFst u) :=
  toFst_analyticFamilyMap (IsBoundedAnalyticFamily.const T₀ T₁ h) u
@[simp] theorem toSnd_map (u : C.ComplexMethodSpace 1) : toSnd (map 1 T₀ T₁ h u) = T₁ (toSnd u) :=
  toSnd_analyticFamilyMap (IsBoundedAnalyticFamily.const T₀ T₁ h) u

/-- The identity maps of the endpoints induce the identity of `[X₀, X₁]_θ`. -/
theorem map_id
    (h : ∀ x : C.inter, C.fstToSum (ContinuousLinearMap.id ℂ X₀ (C.interFst x)) =
      C.sndToSum (ContinuousLinearMap.id ℂ X₁ (C.interSnd x))) :
    map θ (ContinuousLinearMap.id ℂ X₀) (ContinuousLinearMap.id ℂ X₁) h =
      ContinuousLinearMap.id ℂ (C.ComplexMethodSpace θ) := by
  refine ContinuousLinearMap.ext fun u => ?_
  obtain ⟨g, rfl⟩ := mk_surjective u
  rw [map_mk, stripTracesMap_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

section Comp

variable {Z₀ Z₁ U : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℂ Z₀] [NormedAddCommGroup Z₁]
  [NormedSpace ℂ Z₁] [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [ContinuousAdd U]
  [T1Space U] {E : CompatibleCouple ℂ Z₀ Z₁ U} (S₀ : Y₀ →L[ℂ] Z₀) (S₁ : Y₁ →L[ℂ] Z₁)
  (hS : ∀ x : D.inter, E.fstToSum (S₀ (D.interFst x)) = E.sndToSum (S₁ (D.interSnd x)))
  (hST : ∀ x : C.inter,
    E.fstToSum (S₀.comp T₀ (C.interFst x)) = E.sndToSum (S₁.comp T₁ (C.interSnd x)))

/-- The map induced by composites of maps of the endpoints is the composite of the induced maps. -/
theorem map_comp :
    map θ (S₀.comp T₀) (S₁.comp T₁) hST = (map θ S₀ S₁ hS).comp (map θ T₀ T₁ h) := by
  refine ContinuousLinearMap.ext fun u => ?_
  obtain ⟨g, rfl⟩ := mk_surjective u
  rw [map_mk, stripTracesMap_comp T₀ T₁ h S₀ S₁ hS hST, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, map_mk, map_mk]

end Comp

/-- For `0 ≤ θ ≤ 1`, the induced map commutes with the inclusions of the intersections: it sends
the class of `x ∈ X₀ ∩ X₁` to the class of the element `y ∈ Y₀ ∩ Y₁` with first coordinate
`T₀ x`. -/
theorem map_ofInter (hθ : θ ∈ Icc 0 1) {x : C.inter} {y : D.inter}
    (hy : D.interFst y = T₀ (C.interFst x)) : map θ T₀ T₁ h (ofInter θ x) = ofInter θ y := by
  ext
  rw [toSum_map, toSum_ofInter hθ, toSum_ofInter hθ, hy]
  exact C.sumLift_fstToSum _ _ h _

/-- **Exact interpolation of exponent `θ`.** If `‖T₀ x‖ ≤ M₀ ‖x‖` and `‖T₁ x‖ ≤ M₁ ‖x‖` with
`M₀, M₁ ≥ 0`, the induced map `[X₀, X₁]_θ → [Y₀, Y₁]_θ` satisfies
`‖T u‖_θ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖u‖_θ` for `0 ≤ θ ≤ 1`. -/
theorem norm_map_le (hθ : θ ∈ Icc 0 1) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ x, ‖T₀ x‖ ≤ M₀ * ‖x‖) (h₁ : ∀ x, ‖T₁ x‖ ≤ M₁ * ‖x‖) (u : C.ComplexMethodSpace θ) :
    ‖map θ T₀ T₁ h u‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖u‖ :=
  norm_analyticFamilyMap_le (IsBoundedAnalyticFamily.const T₀ T₁ h) hθ hM₀ hM₁ (fun _ => h₀)
    (fun _ => h₁) u

/-- The operator norm form of `ComplexMethodSpace.norm_map_le`. -/
theorem opNorm_map_le (hθ : θ ∈ Icc 0 1) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ x, ‖T₀ x‖ ≤ M₀ * ‖x‖) (h₁ : ∀ x, ‖T₁ x‖ ≤ M₁ * ‖x‖) :
    ‖map θ T₀ T₁ h‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_map_le T₀ T₁ h hθ hM₀ hM₁ h₀ h₁)

/-- **Exact interpolation of exponent `θ`**, in terms of operator norms:
`‖T‖_θ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ` for `0 ≤ θ ≤ 1`. -/
theorem opNorm_map_le_opNorm (hθ : θ ∈ Icc 0 1) :
    ‖map θ T₀ T₁ h‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ :=
  opNorm_map_le T₀ T₁ h hθ (norm_nonneg _) (norm_nonneg _) T₀.le_opNorm T₁.le_opNorm

/-- **Exact interpolation of exponent `θ`** for contractions: if `T₀` and `T₁` do not increase
norms, neither does the induced map `[X₀, X₁]_θ → [Y₀, Y₁]_θ`. -/
theorem norm_map_le_of_norm_le (h₀ : ∀ x, ‖T₀ x‖ ≤ ‖x‖) (h₁ : ∀ x, ‖T₁ x‖ ≤ ‖x‖)
    (u : C.ComplexMethodSpace θ) : ‖map θ T₀ T₁ h u‖ ≤ ‖u‖ := by
  by_cases hθ : θ ∈ Icc 0 1
  · simpa using norm_map_le T₀ T₁ h hθ zero_le_one zero_le_one (fun x => by simpa using h₀ x)
      (fun x => by simpa using h₁ x) u
  · simp [eq_zero_of_notMem hθ u]

end ComplexMethodSpace

end Map

namespace ComplexMethodSpace

/-- **Log-convexity of the complex interpolation norm on `X₀ ∩ X₁`.** For `0 ≤ θ ≤ 1` and
`x ∈ X₀ ∩ X₁`, `‖x‖_θ ≤ ‖x‖_{X₀} ^ (1 - θ) * ‖x‖_{X₁} ^ θ`. -/
theorem norm_ofInter_le_rpow_mul_rpow {θ : ℝ} (hθ : θ ∈ Icc 0 1) (x : C.inter) :
    ‖ofInter θ x‖ ≤ ‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ := by
  -- Stein's theorem for the constant family `z ↦ (λ ↦ λ x)`
  obtain ⟨v, hv, hle⟩ := exists_toSum_eq_sum_smul_and_norm_le_rpow_mul_rpow hθ
    (Finset.univ : Finset Unit) (φ := fun _ _ ↦ 1) (fun _ ↦ x) (fun _ ↦ differentiable_const 1)
    (fun _ ↦ ⟨1, fun _ _ ↦ by simp⟩) (M₀ := ‖C.interFst x‖) (M₁ := ‖C.interSnd x‖)
    (norm_nonneg _) (norm_nonneg _) (fun _ ↦ by simp) (fun _ ↦ by simp)
  have hvx : v = ofInter θ x := toSum_injective (by simp [hv, toSum_ofInter hθ])
  rwa [← hvx]

/-- On `X₀ ∩ X₁`, the `[X₀, X₁]_0` norm coincides with the `X₀` norm. -/
@[simp] theorem norm_ofInter_zero (x : C.inter) : ‖ofInter 0 x‖ = ‖C.interFst x‖ :=
  le_antisymm ((norm_ofInter_le_rpow_mul_rpow ⟨le_rfl, zero_le_one⟩ x).trans_eq (by simp))
    ((congrArg norm (toFst_ofInter x)).symm.trans_le (norm_toFst_le _))

/-- On `X₀ ∩ X₁`, the `[X₀, X₁]_1` norm coincides with the `X₁` norm. -/
@[simp] theorem norm_ofInter_one (x : C.inter) : ‖ofInter 1 x‖ = ‖C.interSnd x‖ :=
  le_antisymm ((norm_ofInter_le_rpow_mul_rpow ⟨zero_le_one, le_rfl⟩ x).trans_eq (by simp))
    ((congrArg norm (toSnd_ofInter x)).symm.trans_le (norm_toSnd_le _))

end ComplexMethodSpace

/-! ### Retracts and isomorphisms of couples -/

section Retract

variable {Y₀ Y₁ W : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [NormedAddCommGroup Y₁]
  [NormedSpace ℂ Y₁] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W]
  [T1Space W] {D : CompatibleCouple ℂ Y₀ Y₁ W} {θ : ℝ}
  (I₀ : X₀ →L[ℂ] Y₀) (I₁ : X₁ →L[ℂ] Y₁)
  (hI : ∀ x : C.inter, D.fstToSum (I₀ (C.interFst x)) = D.sndToSum (I₁ (C.interSnd x)))
  (P₀ : Y₀ →L[ℂ] X₀) (P₁ : Y₁ →L[ℂ] X₁)
  (hP : ∀ y : D.inter, C.fstToSum (P₀ (D.interFst y)) = C.sndToSum (P₁ (D.interSnd y)))

namespace ComplexMethodSpace

/-- **Retracts.** If `P₀`, `P₁` are left inverses of `I₀`, `I₁`, the map
`[Y₀, Y₁]_θ → [X₀, X₁]_θ` induced by `P₀`, `P₁` is a left inverse of the map
`[X₀, X₁]_θ → [Y₀, Y₁]_θ` induced by `I₀`, `I₁`. -/
theorem leftInverse_map (hPI₀ : Function.LeftInverse P₀ I₀) (hPI₁ : Function.LeftInverse P₁ I₁) :
    Function.LeftInverse (map θ P₀ P₁ hP) (map θ I₀ I₁ hI) := fun u => by
  ext
  rw [toSum_map, toSum_map]
  exact leftInverse_sumLift I₀ I₁ hI P₀ P₁ hP hPI₀ hPI₁ _

include hP in
/-- **Retracts.** If `P₀`, `P₁` are left inverses of `I₀`, `I₁`, and `‖P₀ y‖ ≤ N₀ ‖y‖`,
`‖P₁ y‖ ≤ N₁ ‖y‖` with `N₀, N₁ ≥ 0`, then `‖u‖_θ ≤ N₀ ^ (1 - θ) * N₁ ^ θ * ‖I u‖_θ`, where `I`
is the map induced by `I₀`, `I₁`. With `norm_map_le` for `I`, the norm of the retract
`[X₀, X₁]_θ` is equivalent to the norm of its image in `[Y₀, Y₁]_θ`. -/
theorem norm_le_mul_norm_map_of_leftInverse (hPI₀ : Function.LeftInverse P₀ I₀)
    (hPI₁ : Function.LeftInverse P₁ I₁) {N₀ N₁ : ℝ} (hN₀ : 0 ≤ N₀) (hN₁ : 0 ≤ N₁)
    (h₀ : ∀ y, ‖P₀ y‖ ≤ N₀ * ‖y‖) (h₁ : ∀ y, ‖P₁ y‖ ≤ N₁ * ‖y‖) (u : C.ComplexMethodSpace θ) :
    ‖u‖ ≤ N₀ ^ (1 - θ) * N₁ ^ θ * ‖map θ I₀ I₁ hI u‖ := by
  by_cases hθ : θ ∈ Icc 0 1
  · conv_lhs => rw [← leftInverse_map I₀ I₁ hI P₀ P₁ hP hPI₀ hPI₁ u]
    exact norm_map_le P₀ P₁ hP hθ hN₀ hN₁ h₀ h₁ _
  · simp [eq_zero_of_notMem hθ u]

include hP in
/-- **Retracts.** If `P₀`, `P₁` are left inverses of `I₀`, `I₁`, an element `x₀ + x₁` of the sum
space `X₀ + X₁` lies in `[X₀, X₁]_θ` exactly when `I₀ x₀ + I₁ x₁` lies in `[Y₀, Y₁]_θ`. -/
theorem range_toSum_eq_comap_of_leftInverse (hPI₀ : Function.LeftInverse P₀ I₀)
    (hPI₁ : Function.LeftInverse P₁ I₁) :
    LinearMap.range (toSum (C := C) (θ := θ) : C.ComplexMethodSpace θ →ₗ[ℂ] C.SumSpace) =
      (LinearMap.range (toSum (C := D) (θ := θ) : D.ComplexMethodSpace θ →ₗ[ℂ] D.SumSpace)).comap
        (C.sumLift (D.fstToSum.comp I₀) (D.sndToSum.comp I₁) hI :
          C.SumSpace →ₗ[ℂ] D.SumSpace) := by
  ext u
  simp only [LinearMap.mem_range, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨map θ I₀ I₁ hI v, toSum_map I₀ I₁ hI v⟩
  · rintro ⟨w, hw⟩
    refine ⟨map θ P₀ P₁ hP w, ?_⟩
    rw [toSum_map, hw, leftInverse_sumLift I₀ I₁ hI P₀ P₁ hP hPI₀ hPI₁]

include hI in
/-- **Retracts.** If `P₀`, `P₁` are left inverses of `I₀`, `I₁`, then `[X₀, X₁]_θ` is the image
of `[Y₀, Y₁]_θ` under the map `y₀ + y₁ ↦ P₀ y₀ + P₁ y₁` of sum spaces. -/
theorem range_toSum_eq_map_of_leftInverse (hPI₀ : Function.LeftInverse P₀ I₀)
    (hPI₁ : Function.LeftInverse P₁ I₁) :
    LinearMap.range (toSum (C := C) (θ := θ) : C.ComplexMethodSpace θ →ₗ[ℂ] C.SumSpace) =
      (LinearMap.range (toSum (C := D) (θ := θ) : D.ComplexMethodSpace θ →ₗ[ℂ] D.SumSpace)).map
        (D.sumLift (C.fstToSum.comp P₀) (C.sndToSum.comp P₁) hP :
          D.SumSpace →ₗ[ℂ] C.SumSpace) := by
  ext u
  simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨toSum (map θ I₀ I₁ hI v), ⟨_, rfl⟩, ?_⟩
    rw [toSum_map, leftInverse_sumLift I₀ I₁ hI P₀ P₁ hP hPI₀ hPI₁]
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨map θ P₀ P₁ hP w, toSum_map P₀ P₁ hP w⟩

end ComplexMethodSpace

end Retract

section Equiv

variable {Y₀ Y₁ W : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [NormedAddCommGroup Y₁]
  [NormedSpace ℂ Y₁] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W]
  [T1Space W] {D : CompatibleCouple ℂ Y₀ Y₁ W} {θ : ℝ}
  (e₀ : X₀ ≃L[ℂ] Y₀) (e₁ : X₁ ≃L[ℂ] Y₁)
  (h : ∀ x : C.inter, D.fstToSum (e₀ (C.interFst x)) = D.sndToSum (e₁ (C.interSnd x)))
  (hsymm : ∀ y : D.inter,
    C.fstToSum (e₀.symm (D.interFst y)) = C.sndToSum (e₁.symm (D.interSnd y)))

namespace ComplexMethodSpace

variable (θ) in
/-- **Invariance under endpoint isomorphisms.** Isomorphisms `e₀ : X₀ ≃L[ℂ] Y₀` and
`e₁ : X₁ ≃L[ℂ] Y₁` that agree on the intersections, as do their inverses, induce an isomorphism
`[X₀, X₁]_θ ≃L[ℂ] [Y₀, Y₁]_θ`, lying over the map `x₀ + x₁ ↦ e₀ x₀ + e₁ x₁` of sum spaces
(`toSum_mapEquiv`). The norms of `e₀`, `e₁` and of their inverses bound its norm and the norm of
its inverse by `norm_map_le`; if `e₀` and `e₁` preserve norms, so does it (`norm_mapEquiv`). -/
def mapEquiv : C.ComplexMethodSpace θ ≃L[ℂ] D.ComplexMethodSpace θ :=
  ContinuousLinearEquiv.ofContinuousLinearMap (map θ e₀ e₁ h) (map θ e₀.symm e₁.symm hsymm)
    (ContinuousLinearMap.ext fun x ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      exact leftInverse_map (e₀.symm : Y₀ →L[ℂ] X₀) (e₁.symm : Y₁ →L[ℂ] X₁) hsymm
        (e₀ : X₀ →L[ℂ] Y₀) (e₁ : X₁ →L[ℂ] Y₁) h e₀.apply_symm_apply e₁.apply_symm_apply x)
    (ContinuousLinearMap.ext fun x ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      exact leftInverse_map (e₀ : X₀ →L[ℂ] Y₀) (e₁ : X₁ →L[ℂ] Y₁) h
        (e₀.symm : Y₀ →L[ℂ] X₀) (e₁.symm : Y₁ →L[ℂ] X₁) hsymm e₀.symm_apply_apply
        e₁.symm_apply_apply x)

theorem mapEquiv_apply (u : C.ComplexMethodSpace θ) :
    mapEquiv θ e₀ e₁ h hsymm u = map θ e₀ e₁ h u :=
  (rfl)

theorem mapEquiv_symm_apply (v : D.ComplexMethodSpace θ) :
    (mapEquiv θ e₀ e₁ h hsymm).symm v = map θ e₀.symm e₁.symm hsymm v :=
  (rfl)

@[simp]
theorem toSum_mapEquiv (u : C.ComplexMethodSpace θ) :
    toSum (mapEquiv θ e₀ e₁ h hsymm u) =
      C.sumLift (D.fstToSum.comp (e₀ : X₀ →L[ℂ] Y₀)) (D.sndToSum.comp (e₁ : X₁ →L[ℂ] Y₁)) h
        (toSum u) :=
  toSum_map _ _ h u

@[simp]
theorem toSum_mapEquiv_symm (v : D.ComplexMethodSpace θ) :
    toSum ((mapEquiv θ e₀ e₁ h hsymm).symm v) =
      D.sumLift (C.fstToSum.comp (e₀.symm : Y₀ →L[ℂ] X₀))
        (C.sndToSum.comp (e₁.symm : Y₁ →L[ℂ] X₁)) hsymm (toSum v) :=
  toSum_map _ _ hsymm v

/-- If the endpoint isomorphisms `e₀` and `e₁` preserve norms, then so does the induced
isomorphism of complex interpolation spaces. -/
theorem norm_mapEquiv (h₀ : ∀ x, ‖e₀ x‖ = ‖x‖) (h₁ : ∀ x, ‖e₁ x‖ = ‖x‖)
    (u : C.ComplexMethodSpace θ) : ‖mapEquiv θ e₀ e₁ h hsymm u‖ = ‖u‖ := by
  refine le_antisymm (norm_map_le_of_norm_le _ _ h (fun x => (h₀ x).le) (fun x => (h₁ x).le) u)
    ?_
  conv_lhs => rw [← (mapEquiv θ e₀ e₁ h hsymm).symm_apply_apply u, mapEquiv_symm_apply]
  refine norm_map_le_of_norm_le _ _ hsymm (fun y => ?_) (fun y => ?_) _
  · rw [ContinuousLinearEquiv.coe_coe, ← h₀ (e₀.symm y), ContinuousLinearEquiv.apply_symm_apply]
  · rw [ContinuousLinearEquiv.coe_coe, ← h₁ (e₁.symm y), ContinuousLinearEquiv.apply_symm_apply]

end ComplexMethodSpace

end Equiv

end CompatibleCouple

end TauCeti
