/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Gauge.Regularity
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Manifold.FiberBundle.Associated.Section
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Small Sobolev sections with smooth gauge function

Let `P → M` be a principal `G`-bundle over a compact manifold and `dim M < 2 r`. A section `ξ` of
`ad P` of class `H^r` has a continuous gauge function `exp ξ : P → G`
(`TauCeti.AssociatedBundle.sobolevGaugeFunction`). If `exp ξ` is smooth then `ξ` need not be: for
`G = SU(2)`, the sections `ξ = 2 π ν` with `ν² = -1` have gauge function `1`. This file shows that a
section `ξ` which is small in `H^r` is smooth as soon as `exp ξ` is.

By the Sobolev embedding, the values of a small `ξ` lie in a neighbourhood of `0` in the Lie algebra
where the exponential map of `G` is a local diffeomorphism, so that `ξ` is locally the logarithm of
its gauge function. If `G` is not compact, then this only holds in suitable frames: the values of
`ξ` in different frames over a point are related by the adjoint action, which need not preserve
small neighbourhoods. One frame over each point of `M` is enough, since `ξ` is equivariant.

## Main results

* `eventually_exists_ofContMDiffSection_eq_of_contMDiff_sobolevGaugeFunction`, in the namespace
  `TauCeti.AssociatedBundle`: a small section of class `H^r` with smooth gauge function is smooth.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 (Sobolev gauge transformations).
-/

public section

noncomputable section

open Bundle Filter FiberBundle Module MulOpposite TauCeti
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, E)]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)) {r : ℝ}

local notation "I₀" => 𝓘(ℝ, E)

omit [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG] in
/-- For `ξ` small in `H^r`, over every point `x` of the base there is a frame in which the vector
representing `ξ(x)` is a point where the exponential map of `G` is a local diffeomorphism. -/
private theorem eventually_exists_isLocalDiffeomorphAt_mulInvariantExp [T2Space G]
    (hr : finrank ℝ E < 2 * r) :
    ∀ᶠ ξ in 𝓝 (0 : A.sobolevSpace r), ∀ x : M, ∃ y : ManifoldTotalSpace G P,
      ManifoldTotalSpace.proj G P y = x ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, EG) IG ∞
          (fun v : EG ↦ mulInvariantExp (I := IG) (G := G) (v : GroupLieAlgebra IG G))
          ((AdjointModule.of (I := IG) (G := G)).symm
            (sectionFunction (A.continuousSection hr ξ)
              ((ManifoldTotalSpace.homeomorph G P).symm y))) := by
  refine (isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦ ?_).mono
    fun ξ h x ↦ h x (Set.mem_univ x)
  let s := preferredSection G P x
  have hs : ContinuousAt s x := (contMDiffAt_preferredSection (IB := I₀) (IG := IG) (n := 0)
    x).continuousAt
  have hc : Tendsto (fun q : A.sobolevSpace r × M ↦ (AdjointModule.of (I := IG) (G := G)).symm
      (sectionFunction (A.continuousSection hr q.1)
        ((ManifoldTotalSpace.homeomorph G P).symm (s q.2)))) (𝓝 (0, x)) (𝓝 0) := by
    have h := ((AdjointModule.of (I := IG) (G := G)).symm.continuous.comp
      (continuous_uncurry_sectionFunction_continuousSection A hr)).continuousAt.comp
        (f := fun q : A.sobolevSpace r × M ↦ (q.1, s q.2)) (x := (0, x))
        (continuousAt_fst.prodMk (hs.comp continuousAt_snd))
    have h0 : sectionFunction (A.continuousSection hr 0)
        ((ManifoldTotalSpace.homeomorph G P).symm (s x)) = 0 :=
      (sectionFunction_eq_iff _ _ _).2 (by rw [map_zero, Pi.zero_apply, mk_zero])
    exact h.tendsto.trans_eq (congrArg 𝓝 ((congrArg _ h0).trans (map_zero _)))
  filter_upwards [hc.eventually
      (isLocalDiffeomorphAt_mulInvariantExp_modelSpace_zero (I := IG) (G := G)).eventually,
    continuousAt_snd.eventually ((trivializationAt G P x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt G P x))] with q hq hqx
  exact ⟨s q.2, proj_preferredSection hqx, hq⟩

/-- **A small Sobolev section with smooth gauge function is smooth.** Let `dim M < 2 r`. If `ξ` is
a section of `ad P` which is small in `H^r` and whose gauge function `exp ξ` is smooth, then `ξ` is
smooth, that is, it comes from a tensorial zero-form on the total space of `P`. -/
theorem eventually_exists_ofContMDiffSection_eq_of_contMDiff_sobolevGaugeFunction
    (hr : finrank ℝ E < 2 * r) :
    ∀ᶠ ξ in 𝓝 (0 : A.sobolevSpace r),
      ContMDiff (𝓘(ℝ, E).prod IG) IG ∞ (sobolevGaugeFunction (P := P) A hr ξ) →
        ∃ X : adTensorialForms G P I₀ IG 0,
          A.ofContMDiffSection r (adTensorialZeroFormsEquivSection X) = ξ := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  filter_upwards [eventually_exists_isLocalDiffeomorphAt_mulInvariantExp A hr] with ξ hξ hsm
  -- `AdjointModule.of` is a linear equivalence out of the Lie algebra, which is `EG` by definition.
  let e : EG ≃L[ℝ] AdjointModule IG G := AdjointModule.of
  let F : ManifoldTotalSpace G P → AdjointModule IG G := fun y ↦
    sectionFunction (A.continuousSection hr ξ) ((ManifoldTotalSpace.homeomorph G P).symm y)
  have hFc : Continuous fun y ↦ e.symm (F y) :=
    e.symm.continuous.comp <| (continuous_uncurry_sectionFunction_continuousSection A hr).comp
      (.prodMk_right ξ)
  have hF : ContMDiff (𝓘(ℝ, E).prod IG) 𝓘(ℝ, AdjointModule IG G) ∞ F := by
    intro y
    obtain ⟨y', hy', hloc⟩ := hξ (ManifoldTotalSpace.proj G P y)
    obtain ⟨g, rfl⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G hy'.symm
    -- In frames near `y'`, the vector representing `ξ` is the logarithm of `exp ξ`.
    have h₁ : ContMDiffAt (𝓘(ℝ, E).prod IG) 𝓘(ℝ, EG) ∞ (fun z ↦ e.symm (F z)) (op g • y) :=
      (IsLocalDiffeomorphAt.comp_contMDiffAt_iff (f := fun z ↦ e.symm (F z)) hloc
        hFc.continuousAt).1 (hsm.contMDiffAt.congr_of_eventuallyEq
          (.of_forall fun z ↦ (sobolevGaugeFunction_apply A hr ξ z).symm))
    have h₂ : ContMDiffAt (𝓘(ℝ, E).prod IG) 𝓘(ℝ, AdjointModule IG G) ∞ F (op g • y) :=
      (e.contDiff.contMDiff.contMDiffAt.comp _ h₁).congr_of_eventuallyEq
        (.of_forall fun z ↦ (e.apply_symm_apply _).symm)
    -- The vector representing `ξ` is equivariant, so it is smooth on the whole fibre.
    refine ((contMDiffAt_const (I' := IG) (c := g)).smul
      (h₂.comp y (contMDiff_const_smul (op g)).contMDiffAt)).congr_of_eventuallyEq
        (.of_forall fun z ↦ ?_)
    obtain ⟨⟨x, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective z
    simp only [F, Pi.smul_apply', Function.comp_apply, ManifoldTotalSpace.smul_homeomorph,
      Homeomorph.symm_apply_apply, sectionFunction_smul, smul_inv_smul]
  have hσ := (contMDiff_sectionFunction_iff (IB := I₀) (IG := IG)
    (IF := 𝓘(ℝ, AdjointModule IG G)) (n := ∞) (A.continuousSection hr ξ)).1 hF
  let σ : Cₛ^∞⟮I₀; AdjointModule IG G, AdjointBundle IG G P⟯ :=
    ⟨A.continuousSection hr ξ,
      ((ManifoldTotalSpace.contMDiff_homeomorph_symm ∞ _ _ I₀).comp hσ).congr
        fun _ ↦ (Homeomorph.symm_apply_apply _ _).symm⟩
  refine ⟨adTensorialZeroFormsEquivSection.symm σ, A.continuousSection_injective hr ?_⟩
  -- The function underlying `σ` is by definition the continuous representative of `ξ`.
  exact (congrArg (fun τ ↦ A.continuousSection hr (A.ofContMDiffSection r τ))
    (LinearEquiv.apply_symm_apply _ σ)).trans (A.continuousSection_ofContMDiffSection hr σ)

end TauCeti.AssociatedBundle
