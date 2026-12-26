/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Gauge
public import TauCeti.Topology.VectorBundle.Associated.LinearMap
import TauCeti.Geometry.Lie.FundamentalVectorField.Faithful
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# The endomorphism of an associated bundle defined by a gauge function

Let `P → B` be a principal `G`-bundle and let `G` act continuously and linearly on a normed space
`F`. A map `u : P → G` with `u(p · g) = g⁻¹ u(p) g`, a *gauge function*, defines the endomorphism

`ρ(u) [p, v] = [p, u(p) v]`

of the associated bundle `P ×_G F` (`TauCeti.AssociatedBundle.gaugeEndomorphism`), without any
continuity of `u`. For a smooth gauge transformation this is the gauge action
`TauCeti.AssociatedBundle.gaugeAction`. The definition for arbitrary `u` serves gauge
transformations of low regularity, which are studied through the section `ρ(u)` of the vector
bundle `End(P ×_G F)`.

In the preferred charts at `x` the endomorphism is the operator of `u(s₀ y)` on `F`, where `s₀` is
the preferred local section of `P`
(`TauCeti.AssociatedBundle.inCoordinates_gaugeEndomorphism`). Two facts about the representation
`G → End(F)` then transfer to gauge functions.

* If `G` is compact its image is closed, so a continuous section of `End(P ×_G F)` that comes from a
  gauge function over a dense set comes from a gauge function everywhere
  (`TauCeti.AssociatedBundle.exists_gaugeEndomorphism_eq_of_dense`).
* If moreover the action is faithful, `G` is smoothly embedded in `End(F)`
  (`TauCeti.isSmoothEmbedding_coe_smulLeft`), so `u` is a smooth gauge transformation exactly when
  `ρ(u)` is a smooth section
  (`TauCeti.AssociatedBundle.mem_gaugeGroup_iff_contMDiff_gaugeEndomorphism`).

## Main definitions

* `TauCeti.AssociatedBundle.gaugeEndomorphism`: the endomorphism `ρ(u)`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.14 (the gauge group and its action on associated bundles).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (gauge transformations as sections of a bundle of endomorphisms).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MulOpposite Set TauCeti.PrincipalBundle
open scoped ContDiff Manifold Topology

namespace TauCeti.AssociatedBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

section Algebra

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [DistribMulAction G F] [SMulCommClass G 𝕜 F]
  [ContinuousSMul G F] {u v : ManifoldTotalSpace G P → G}

variable (𝕜 F) in
/-- The **endomorphism of `P ×_G F` defined by a gauge function** `u : P → G`, equivariant as
`u(p · g) = g⁻¹ u(p) g` but with no regularity, is `ρ(u) [p, v] = [p, u(p) v]` in every frame `p`
(`TauCeti.AssociatedBundle.gaugeEndomorphism_mk`). It is defined by this formula in one frame of
each fibre. For a smooth gauge transformation it is the gauge action
(`TauCeti.AssociatedBundle.gaugeEndomorphism_coe`). -/
def gaugeEndomorphism (u : ManifoldTotalSpace G P → G) (b : B) :
    AssociatedBundle G P F b →L[𝕜] AssociatedBundle G P F b :=
  let p : P b := (FiberBundle.homeomorphAt G P b).symm 1
  (mkContinuousLinearEquiv 𝕜 G p).arrowCongr (mkContinuousLinearEquiv 𝕜 G p)
    (ContinuousLinearEquiv.smulLeft (u (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩)) : F ≃L[𝕜] F)

/-- **The endomorphism of a gauge function in a frame**: `ρ(u) [p, v] = [p, u(p) v]`. -/
theorem gaugeEndomorphism_mk
    (hu : ∀ (g : G) (x : ManifoldTotalSpace G P), u (op g • x) = g⁻¹ * u x * g)
    {b : B} (p : P b) (w : F) :
    gaugeEndomorphism 𝕜 F u b (mk G p w) =
      mk G p (u (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) • w) := by
  set q : P b := (FiberBundle.homeomorphAt G P b).symm 1 with hq
  obtain ⟨d, rfl⟩ : ∃ d : G, op d • q = p := ⟨division G q p, smul_division q p⟩
  have hp : ManifoldTotalSpace.homeomorph G P ⟨b, op d • q⟩ =
      op d • ManifoldTotalSpace.homeomorph G P ⟨b, q⟩ :=
    (ManifoldTotalSpace.smul_homeomorph (op d) (⟨b, q⟩ : TotalSpace G P)).symm
  rw [gaugeEndomorphism, ← hq, hp, hu, mk_smul, mk_smul, ContinuousLinearEquiv.arrowCongr_apply,
    mkContinuousLinearEquiv_symm_apply_mk, division_self, one_smul, mkContinuousLinearEquiv_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.smulLeft_apply_apply, smul_smul,
    smul_smul, mul_assoc, mul_inv_cancel_left]

/-- The endomorphism of a smooth gauge transformation is its gauge action. -/
@[simp]
theorem gaugeEndomorphism_coe [ChartedSpace HB B] [ChartedSpace HG G] [LieGroup IG ∞ G]
    (u : gaugeGroup G P IB IG) (b : B) :
    gaugeEndomorphism 𝕜 F (u : ManifoldTotalSpace G P → G) b = gaugeAction 𝕜 F b u := by
  ext w
  obtain ⟨p, w, rfl⟩ := exists_mk (G := G) w
  rw [gaugeEndomorphism_mk (apply_op_smul_of_mem_gaugeGroup u.property),
    ContinuousLinearEquiv.coe_coe, gaugeAction_mk]

/-- For a faithful representation, the endomorphism over `b` determines the gauge function on the
fibre over `b`. -/
theorem apply_eq_of_gaugeEndomorphism_eq [FaithfulSMul G F]
    (hu : ∀ (g : G) (x : ManifoldTotalSpace G P), u (op g • x) = g⁻¹ * u x * g)
    (hv : ∀ (g : G) (x : ManifoldTotalSpace G P), v (op g • x) = g⁻¹ * v x * g) {b : B}
    (h : gaugeEndomorphism 𝕜 F u b = gaugeEndomorphism 𝕜 F v b) (p : P b) :
    u (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) =
      v (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) := by
  refine FaithfulSMul.eq_of_smul_eq_smul fun w : F ↦ (mk_bijective (G := G) p).1 ?_
  rw [← gaugeEndomorphism_mk (𝕜 := 𝕜) hu, ← gaugeEndomorphism_mk (𝕜 := 𝕜) hv, h]

/-- **Recognizing endomorphisms of gauge functions.** If over every point the fibre map `σ b` acts
in some frame as an element of `G`, then `σ` is the endomorphism of a gauge function. -/
theorem exists_gaugeEndomorphism_eq
    {σ : ∀ b, AssociatedBundle G P F b →L[𝕜] AssociatedBundle G P F b}
    (hσ : ∀ b, ∃ (p : P b) (g : G), ∀ w : F, σ b (mk G p w) = mk G p (g • w)) :
    ∃ u : ManifoldTotalSpace G P → G,
      (∀ (g : G) (x : ManifoldTotalSpace G P), u (op g • x) = g⁻¹ * u x * g) ∧
        ∀ b, gaugeEndomorphism 𝕜 F u b = σ b := by
  choose p g hg using hσ
  -- In the frame `p b · h` the fibre map acts as `h⁻¹ (g b) h`.
  let φ (z : TotalSpace G P) : G := (division G (p z.proj) z.snd)⁻¹ * g z.proj *
    division G (p z.proj) z.snd
  have hu (h : G) (x : ManifoldTotalSpace G P) :
      φ ((ManifoldTotalSpace.homeomorph G P).symm (op h • x)) =
        h⁻¹ * φ ((ManifoldTotalSpace.homeomorph G P).symm x) * h := by
    obtain ⟨⟨b, q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
    rw [ManifoldTotalSpace.smul_homeomorph, Homeomorph.symm_apply_apply,
      Homeomorph.symm_apply_apply]
    -- The action on the total space is the action on the fibre.
    change (division G (p b) (op h • q))⁻¹ * g b * division G (p b) (op h • q) = _
    rw [division_smul_right]
    simp only [φ, mul_inv_rev, mul_assoc]
  refine ⟨fun x ↦ φ ((ManifoldTotalSpace.homeomorph G P).symm x), hu, fun b ↦ ?_⟩
  ext w
  obtain ⟨w, rfl⟩ := (mk_bijective (G := G) (p b)).2 w
  rw [gaugeEndomorphism_mk hu, hg, Homeomorph.symm_apply_apply]
  simp only [φ, division_self, inv_one, one_mul, mul_one]

/-- **The endomorphism of a gauge function in the preferred charts** at `x` is the operator of
`u(s₀ y)`, for the preferred section `s₀` of `P` at `x`. -/
theorem inCoordinates_gaugeEndomorphism [VectorBundle 𝕜 F (AssociatedBundle G P F)]
    (hu : ∀ (g : G) (x : ManifoldTotalSpace G P), u (op g • x) = g⁻¹ * u x * g) {x y : B}
    (hy : y ∈ (trivializationAt G P x).baseSet) :
    ContinuousLinearMap.inCoordinates F (AssociatedBundle G P F) F (AssociatedBundle G P F)
        x y x y (gaugeEndomorphism 𝕜 F u y) =
      (ContinuousLinearEquiv.smulLeft (u (preferredSection G P x y)) : F ≃L[𝕜] F) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  ext w
  rw [inCoordinates_apply_eq hy, gaugeEndomorphism_mk hu, mkContinuousLinearEquiv_symm_apply_mk,
    division_self, one_smul, preferredSection_def]
  rfl

end Algebra

section Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F] [CompactSpace G]
  {u : ManifoldTotalSpace G P → G}

/-- **The endomorphisms of gauge functions form a closed condition.** Let `G` be compact.
If a continuous section `σ` of `End(P ×_G F)` agrees on a dense set with the endomorphism of a gauge
function, then it is the endomorphism of a gauge function everywhere: the image of `G` in `End(F)`
is closed. -/
theorem exists_gaugeEndomorphism_eq_of_dense
    (hu : ∀ (g : G) (x : ManifoldTotalSpace G P), u (op g • x) = g⁻¹ * u x * g)
    {σ : ∀ b, AssociatedBundle G P F b →L[ℝ] AssociatedBundle G P F b}
    (hσ : Continuous fun b ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun b ↦ AssociatedBundle G P F b →L[ℝ] AssociatedBundle G P F b) b (σ b))
    (hd : Dense {b | gaugeEndomorphism ℝ F u b = σ b}) :
    ∃ v : ManifoldTotalSpace G P → G,
      (∀ (g : G) (x : ManifoldTotalSpace G P), v (op g • x) = g⁻¹ * v x * g) ∧
        ∀ b, gaugeEndomorphism ℝ F v b = σ b := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  refine exists_gaugeEndomorphism_eq fun b ↦ ?_
  have hb := mem_baseSet_trivializationAt G P b
  -- Near `b`, in the preferred charts at `b`, `σ` is a continuous family of operators of `F`.
  have hc := ((continuousAt_hom_bundle _ _).1 (hσ.continuousAt (x := b))).2
  have hK : IsClosed (range fun g : G ↦
      ((ContinuousLinearEquiv.smulLeft g : F ≃L[ℝ] F) : F →L[ℝ] F)) :=
    (isCompact_range (continuous_clm_apply.2 fun w ↦
      (continuous_id.smul continuous_const : Continuous fun g : G ↦ g • w))).isClosed
  obtain ⟨g, hg⟩ := hK.mem_of_frequently_of_tendsto (((mem_closure_iff_frequently.1
    (hd b)).and_eventually ((trivializationAt G P b).open_baseSet.mem_nhds hb)).mono fun y hy ↦
      ⟨_, (inCoordinates_gaugeEndomorphism hu hy.2).symm.trans (by rw [hy.1])⟩) hc
  refine ⟨(trivializationAt G P b).symm b 1, g, fun w ↦ ?_⟩
  have h := (DFunLike.congr_fun hg w).trans (inCoordinates_apply_eq hb (σ b) w)
  rw [ContinuousLinearEquiv.eq_symm_apply, mkContinuousLinearEquiv_apply] at h
  exact h.symm

end Topology

section Smooth

variable [ChartedSpace HB B] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ G P IB IG]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]
  {u : ManifoldTotalSpace G P → G}

omit [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The endomorphism of a smooth gauge transformation is a smooth section of `End(P ×_G F)`. -/
theorem contMDiff_gaugeEndomorphism (hu : u ∈ gaugeGroup G P IB IG) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) ∞ fun b ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun b ↦ AssociatedBundle G P F b →L[ℝ] AssociatedBundle G P F b) b
        (gaugeEndomorphism ℝ F u b) := by
  intro x
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
  refine ((contMDiff_coe_smulLeft (I := IG) (V := F) _).comp x
    ((contMDiff_of_mem_gaugeGroup hu _).comp x
      (contMDiffAt_preferredSection x))).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt G P x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt G P x)] with y hy
  exact inCoordinates_gaugeEndomorphism (apply_op_smul_of_mem_gaugeGroup hu) hy

variable [FaithfulSMul G F] [CompactSpace G]

/-- **Regularity of gauge functions is regularity of their endomorphisms.** Let `G` be compact and
act faithfully on `F`. If the endomorphism `ρ(u)` of a gauge function `u` is a smooth section of
`End(P ×_G F)`, then `u` is smooth: `G` is smoothly embedded in `End(F)`. -/
theorem contMDiff_of_contMDiff_gaugeEndomorphism [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (hu : ∀ (g : G) (x : ManifoldTotalSpace G P), u (op g • x) = g⁻¹ * u x * g)
    (h : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) ∞ fun b ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun b ↦ AssociatedBundle G P F b →L[ℝ] AssociatedBundle G P F b) b
        (gaugeEndomorphism ℝ F u b)) :
    ContMDiff (IB.prod IG) IG ∞ u := by
  intro x
  set b := ManifoldTotalSpace.proj G P x
  have hb := mem_baseSet_trivializationAt G P b
  have hπ : ContMDiffAt (IB.prod IG) IB ∞ (ManifoldTotalSpace.proj G P) x :=
    ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG x
  -- `y ↦ u(s₀ y)` is smooth at `b`, since its composite with `G → End(F)` is.
  have hs : ContMDiffAt IB IG ∞ (fun y ↦ u (preferredSection G P b y)) b := by
    refine (isSmoothEmbedding_coe_smulLeft (I := IG) (V := F)).contMDiffAt_iff_comp.2 ?_
    refine (contMDiffAt_hom_bundle _ |>.1 (h b)).2.congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt G P b).open_baseSet.mem_nhds hb] with y hy
    exact (inCoordinates_gaugeEndomorphism hu hy).symm
  -- A point is `x = s₀(π x) · h(x)`, so `u(x) = h(x)⁻¹ u(s₀(π x)) h(x)`.
  have hf : ContMDiffAt (IB.prod IG) IG ∞ (ManifoldTotalSpace.fiberCoord G P b) x :=
    ManifoldTotalSpace.contMDiffAt_fiberCoord hb
  refine ((hf.inv.mul (hs.comp x hπ)).mul hf).congr_of_eventuallyEq ?_
  filter_upwards [hπ.continuousAt.eventually ((trivializationAt G P b).open_baseSet.mem_nhds hb)]
    with y hy
  conv_lhs => rw [← op_fiberCoord_smul_preferredSection hy, hu]
  rfl

/-- **Smooth gauge transformations through a faithful representation**: a gauge function is a gauge
transformation exactly when its endomorphism is a smooth section of `End(P ×_G F)`. -/
theorem mem_gaugeGroup_iff_contMDiff_gaugeEndomorphism [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (hu : ∀ (g : G) (x : ManifoldTotalSpace G P), u (op g • x) = g⁻¹ * u x * g) :
    u ∈ gaugeGroup G P IB IG ↔
      ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) ∞ fun b ↦ TotalSpace.mk' (F →L[ℝ] F)
        (E := fun b ↦ AssociatedBundle G P F b →L[ℝ] AssociatedBundle G P F b) b
          (gaugeEndomorphism ℝ F u b) :=
  ⟨contMDiff_gaugeEndomorphism, fun h ↦
    mem_gaugeGroup_iff.2 ⟨contMDiff_of_contMDiff_gaugeEndomorphism hu h, hu⟩⟩

end Smooth

end TauCeti.AssociatedBundle
