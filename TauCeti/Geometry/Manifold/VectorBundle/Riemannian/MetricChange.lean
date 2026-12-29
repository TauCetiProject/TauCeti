/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Topology.VectorBundle.Riemannian.MetricChange.Between
import TauCeti.Analysis.InnerProductSpace.Positive.MetricChange.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual

/-!
# Smooth canonical transport between bundle metrics

Two positive metrics `h` and `k` on a finite-dimensional real vector bundle `E` determine in each
fibre the canonical transport `(h b).metricChangeBetween (k b)`: the inverse square root of the
Riesz operator of `k` relative to `h`, read back on the original fibre. It is positive and
self-adjoint for `h b` and carries `h b` to `k b`, and it is chosen without any eigenbasis. Over a
topological base it is continuous on the total space
(`Bundle.ContinuousRiemannianMetric.metricChangeBetweenHomeomorph`).

This file shows that the transport is as smooth as the metrics. If `h` and `k` are `C^n` sections
of the bundle of bilinear forms near a point and their Riesz operators are strictly positive, the
transports form a section of the endomorphism bundle which is `C^n` at that point
(`ContMDiffAt.clm_bundle_metricChangeBetween`), for every `n`, including real analyticity. In a
trivialization the two metrics become families of forms on a fixed fibre, where the transport is a
`C^n` function of the pair of forms (`ContDiffOn.metricChangeBetween`, built from the square root of
the continuous functional calculus); the coordinate change is absorbed by the naturality of the
transport under linear changes of coordinates
(`ContinuousLinearMap.metricChangeBetween_bilinearComp`). So no smoothly varying eigenbasis of one
metric relative to the other is needed; such an eigenbasis need not exist.

For two `C^n` Riemannian metrics `h` and `k` on `E`, the transport is therefore a `C^n`
diffeomorphism of the total space over the identity of the base
(`Bundle.ContMDiffRiemannianMetric.metricChangeBetweenDiffeomorph`), whose inverse is the transport
from `k` to `h`, and which is a fibrewise isometry from `h` to `k`
(`Bundle.ContinuousRiemannianMetric.inner_metricChangeBetween_metricChangeBetween`). When the
given inner products on the fibres vary `C^n` as well, the transport from them to `h` is the `C^n`
diffeomorphism `Bundle.ContMDiffRiemannianMetric.metricChangeDiffeomorph`, whose inverse
applies the square root of the Riesz operator of `h` in each fibre.

## Main results

* `ContMDiffAt.metricChangeBetween`: the canonical transport between two `C^n` families of positive
  bilinear forms on a fixed finite-dimensional space, parametrized by a manifold, is `C^n`.
* `ContMDiffAt.clm_bundle_metricChangeBetween`, `ContMDiff.clm_bundle_metricChangeBetween`: the
  canonical transports between two `C^n` families of positive bilinear forms on the fibres along a
  map into the base form a `C^n` map into the endomorphism bundle. This covers sections over the
  base and families of sections depending on a parameter.
* `Bundle.ContMDiffRiemannianMetric.metricChangeBetweenDiffeomorph`: the canonical transport between
  two `C^n` Riemannian metrics, as a `C^n` diffeomorphism of the total space; its underlying
  homeomorphism is `Bundle.ContinuousRiemannianMetric.metricChangeBetweenHomeomorph`.
* `Bundle.ContMDiffRiemannianMetric.metricChangeDiffeomorph`: the canonical transport from the given
  `C^n` fibre inner products to a `C^n` Riemannian metric, as a `C^n` diffeomorphism; its underlying
  homeomorphism is `Bundle.ContinuousRiemannianMetric.metricChangeHomeomorph`.

## References

* R. Bhatia, *Positive Definite Matrices*, Princeton University Press, 2007, Chapter 1
  (positive square roots and congruences of inner products).
* J. Milnor and J. Stasheff, *Characteristic Classes*, Princeton University Press, 1974, §2
  (Euclidean vector bundles).
-/

public section

noncomputable section

open Bundle Filter InnerProductSpace Set
open scoped ContDiff Manifold Topology

/-- The Riesz operator of a real bilinear form, written as Mathlib's `InnerProductSpace.Dual`
writes it. -/
local postfix:1024 "♯" => continuousLinearMapOfBilin (𝕜 := ℝ)

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)] [∀ b, FiniteDimensional ℝ (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- **The canonical transport between two smoothly varying metrics on a fixed space is smooth.**
Let `β` and `γ` be families of bilinear forms on a finite-dimensional real inner product space `W`,
parametrized by a manifold and `C^n` at `x`, with strictly positive Riesz operators near `x`. Then
the canonical transports `(β y).metricChangeBetween (γ y)` are `C^n` at `x`. -/
theorem ContMDiffAt.metricChangeBetween {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {β γ : M → W →L[ℝ] W →L[ℝ] ℝ} {x : M}
    (hβ : ContMDiffAt IM 𝓘(ℝ, W →L[ℝ] W →L[ℝ] ℝ) n β x)
    (hγ : ContMDiffAt IM 𝓘(ℝ, W →L[ℝ] W →L[ℝ] ℝ) n γ x)
    (hβpos : ∀ᶠ y in 𝓝 x, IsStrictlyPositive (β y)♯)
    (hγpos : ∀ᶠ y in 𝓝 x, IsStrictlyPositive (γ y)♯) :
    ContMDiffAt IM 𝓘(ℝ, W →L[ℝ] W) n (fun y ↦ (β y).metricChangeBetween (γ y)) x := by
  -- On pairs of positive forms, the transport is a `C^n` function of the pair.
  let P : Set ((W →L[ℝ] W →L[ℝ] ℝ) × (W →L[ℝ] W →L[ℝ] ℝ)) :=
    {p | IsStrictlyPositive p.1♯ ∧ IsStrictlyPositive p.2♯}
  have hP : ContDiffOn ℝ n (fun p : (W →L[ℝ] W →L[ℝ] ℝ) × (W →L[ℝ] W →L[ℝ] ℝ) ↦
      p.1.metricChangeBetween p.2) P :=
    contDiffOn_fst.metricChangeBetween contDiffOn_snd (fun _ hp ↦ hp.1) fun _ hp ↦ hp.2
  have hU := hβpos.and hγpos
  exact (ContDiffWithinAt.comp_contMDiffWithinAt (f := fun y ↦ (β y, γ y)) (x := x)
    (hP.contDiffWithinAt hU.self_of_nhds) (hβ.prodMk_space hγ).contMDiffWithinAt
      fun _ hy ↦ hy).contMDiffAt hU

section Family

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {b : M → B}

omit [∀ b, FiniteDimensional ℝ (E b)] in
/-- A family `β m` of bilinear forms on the fibres `E (b m)` which is `C^n` at `x`, read in the
preferred trivialization at `b x`, is a family of bilinear forms on the model fibre which is `C^n`
at `x`. For `b = id` this is `TauCeti.Manifold.exists_contMDiffAt_apply_eq_apply_symm`. -/
private theorem exists_contMDiffAt_apply_eq_apply_symm_along
    {β : ∀ m, E (b m) →L[ℝ] E (b m) →L[ℝ] ℝ} {x : M}
    (hβ : ContMDiffAt IM (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun b ↦ E b →L[ℝ] E b →L[ℝ] ℝ) (b m)
        (β m)) x) :
    ∃ φ : M → F →L[ℝ] F →L[ℝ] ℝ, ContMDiffAt IM 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) n φ x ∧
      ∀ m, b m ∈ (trivializationAt F E (b x)).baseSet → ∀ u v,
        φ m u v = β m ((trivializationAt F E (b x)).symm (b m) u)
          ((trivializationAt F E (b x)).symm (b m) v) := by
  refine ⟨_, ((contMDiffAt_hom_bundle _).1 hβ).2, fun m hm u v ↦ ?_⟩
  rw [inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₃ := ℝ) (E₃ := Trivial B ℝ) hm hm (Set.mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]

/-- **The canonical transport between two smooth bundle metrics is smooth.** Let `β m` and `γ m` be
bilinear forms on the fibres `E (b m)` of `E` along a map `b : M → B`, which are `C^n` at `x₀` as
maps into the bundle of bilinear forms, with strictly positive Riesz operators near `x₀`. Then the
canonical transports `(β m).metricChangeBetween (γ m)` are `C^n` at `x₀` as a map into the
endomorphism bundle. For `b = id` these are sections over `B`; for `b = Prod.snd : P × B → B` they
are families of sections, jointly `C^n` in the parameter and the point. -/
theorem ContMDiffAt.clm_bundle_metricChangeBetween {β γ : ∀ m, E (b m) →L[ℝ] E (b m) →L[ℝ] ℝ}
    {x₀ : M}
    (hβ : ContMDiffAt IM (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun b ↦ E b →L[ℝ] E b →L[ℝ] ℝ) (b m)
        (β m)) x₀)
    (hγ : ContMDiffAt IM (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun b ↦ E b →L[ℝ] E b →L[ℝ] ℝ) (b m)
        (γ m)) x₀)
    (hβpos : ∀ᶠ m in 𝓝 x₀, IsStrictlyPositive (β m)♯)
    (hγpos : ∀ᶠ m in 𝓝 x₀, IsStrictlyPositive (γ m)♯) :
    ContMDiffAt IM (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ E b →L[ℝ] E b) (b m)
        ((β m).metricChangeBetween (γ m))) x₀ := by
  have hb : ContMDiffAt IM IB n b x₀ := ((contMDiffAt_hom_bundle _).1 hβ).1
  rw [contMDiffAt_hom_bundle]
  refine ⟨hb, ?_⟩
  have hx₀ := mem_baseSet_trivializationAt F E (b x₀)
  have hU : ∀ᶠ m in 𝓝 x₀, b m ∈ (trivializationAt F E (b x₀)).baseSet :=
    hb.continuousAt.eventually ((trivializationAt F E (b x₀)).open_baseSet.mem_nhds hx₀)
  -- The fibre over `b x₀` serves as a Hilbert model for the coordinates of the trivialization at
  -- `b x₀`, through `T`; read there through `K m : E (b x₀) ≃ E (b m)`, both forms vary `C^n`.
  let T : E (b x₀) ≃L[ℝ] F := (trivializationAt F E (b x₀)).continuousLinearEquivAt ℝ (b x₀) hx₀
  let K (m : M) (hm : b m ∈ (trivializationAt F E (b x₀)).baseSet) : E (b x₀) ≃L[ℝ] E (b m) :=
    T.trans ((trivializationAt F E (b x₀)).continuousLinearEquivAt ℝ (b m) hm).symm
  let pull := (ContinuousLinearMap.compL ℝ (E (b x₀)) F ℝ).flip (T : E (b x₀) →L[ℝ] F)
  obtain ⟨βc, hβc, hβc_apply⟩ := exists_contMDiffAt_apply_eq_apply_symm_along hβ
  obtain ⟨γc, hγc, hγc_apply⟩ := exists_contMDiffAt_apply_eq_apply_symm_along hγ
  let βr (m : M) : E (b x₀) →L[ℝ] E (b x₀) →L[ℝ] ℝ :=
    pull.comp ((βc m).comp (T : E (b x₀) →L[ℝ] F))
  let γr (m : M) : E (b x₀) →L[ℝ] E (b x₀) →L[ℝ] ℝ :=
    pull.comp ((γc m).comp (T : E (b x₀) →L[ℝ] F))
  have hr {δ : ∀ m, E (b m) →L[ℝ] E (b m) →L[ℝ] ℝ} {δc : M → F →L[ℝ] F →L[ℝ] ℝ} {m : M}
      (hm : b m ∈ (trivializationAt F E (b x₀)).baseSet)
      (hδ : ∀ u v, δc m u v = δ m ((trivializationAt F E (b x₀)).symm (b m) u)
        ((trivializationAt F E (b x₀)).symm (b m) v)) :
      pull.comp ((δc m).comp (T : E (b x₀) →L[ℝ] F)) =
        (δ m).bilinearComp (K m hm : E (b x₀) →L[ℝ] E (b m)) (K m hm : E (b x₀) →L[ℝ] E (b m)) := by
    ext u v
    simp [pull, K, hδ, Trivialization.continuousLinearEquivAt_symm_apply]
  have hβr_eq (m : M) (hm) : βr m = _ := hr hm (hβc_apply m hm)
  have hγr_eq (m : M) (hm) : γr m = _ := hr hm (hγc_apply m hm)
  have hC : ContMDiffAt IM 𝓘(ℝ, E (b x₀) →L[ℝ] E (b x₀)) n
      (fun m ↦ (βr m).metricChangeBetween (γr m)) x₀ := by
    refine ContMDiffAt.metricChangeBetween (β := βr) (γ := γr)
      (contMDiffAt_const.clm_comp (hβc.clm_comp contMDiffAt_const))
      (contMDiffAt_const.clm_comp (hγc.clm_comp contMDiffAt_const)) ?_ ?_ <;>
      filter_upwards [hU, hβpos, hγpos] with m hm hβm hγm
    · rw [hβr_eq m hm]
      exact ContinuousLinearMap.isStrictlyPositive_continuousLinearMapOfBilin_bilinearComp_equiv
        _ _ hβm
    · rw [hγr_eq m hm]
      exact ContinuousLinearMap.isStrictlyPositive_continuousLinearMapOfBilin_bilinearComp_equiv
        _ _ hγm
  -- In the coordinates of the trivialization, the transport is the transport of the forms read
  -- on `E (b x₀)`, by naturality of the transport under the linear change of coordinates `K m`.
  refine ((contMDiffAt_const (c := (T : E (b x₀) →L[ℝ] F))).clm_comp
    (hC.clm_comp (contMDiffAt_const (c := (T.symm : F →L[ℝ] E (b x₀)))))).congr_of_eventuallyEq ?_
  filter_upwards [hU, hβpos, hγpos] with m hm hβm hγm
  rw [ContinuousLinearMap.inCoordinates_eq hm hm]
  ext f
  have hnat := ContinuousLinearMap.metricChangeBetween_bilinearComp (β m) (γ m) (K m hm) hβm hγm
    (T.symm f)
  rw [← hβr_eq m hm, ← hγr_eq m hm] at hnat
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hnat]
  simp [T, K, Trivialization.apply_mk_symm, hx₀]

/-- **The canonical transport between two smooth bundle metrics is smooth.** If `β m` and `γ m` are
bilinear forms on the fibres `E (b m)`, `C^n` as maps into the bundle of bilinear forms, with
strictly positive Riesz operators, the canonical transports `(β m).metricChangeBetween (γ m)` are
`C^n` as a map into the endomorphism bundle. -/
theorem ContMDiff.clm_bundle_metricChangeBetween {β γ : ∀ m, E (b m) →L[ℝ] E (b m) →L[ℝ] ℝ}
    (hβ : ContMDiff IM (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun b ↦ E b →L[ℝ] E b →L[ℝ] ℝ) (b m)
        (β m)))
    (hγ : ContMDiff IM (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun b ↦ E b →L[ℝ] E b →L[ℝ] ℝ) (b m)
        (γ m)))
    (hβpos : ∀ m, IsStrictlyPositive (β m)♯) (hγpos : ∀ m, IsStrictlyPositive (γ m)♯) :
    ContMDiff IM (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ E b →L[ℝ] E b) (b m)
        ((β m).metricChangeBetween (γ m))) := fun x₀ ↦
  (hβ x₀).clm_bundle_metricChangeBetween (hγ x₀) (.of_forall hβpos) (.of_forall hγpos)

end Family

namespace Bundle.ContMDiffRiemannianMetric

variable (h k : ContMDiffRiemannianMetric IB n F E)

/-- The canonical transport between two `C^n` Riemannian metrics acts as a `C^n` map of the
total space. -/
theorem contMDiff_metricChangeBetween :
    ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n fun p : TotalSpace F E ↦
      (⟨p.proj, (h.inner p.proj).metricChangeBetween (k.inner p.proj) p.snd⟩ : TotalSpace F E) :=
  ((h.contMDiff.clm_bundle_metricChangeBetween k.contMDiff
    h.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner
    k.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner).comp
      (contMDiff_proj E)).clm_bundle_apply contMDiff_id

/-- **The canonical transport between two `C^n` Riemannian metrics**, as a `C^n` diffeomorphism
of the total space over the identity of the base. It applies the canonical transport
`(h b).metricChangeBetween (k b)` in each fibre, a fibrewise isometry from `h` to `k`
(`Bundle.ContinuousRiemannianMetric.inner_metricChangeBetween_metricChangeBetween`), and its
inverse is the canonical transport from `k` to
`h` (`metricChangeBetweenDiffeomorph_symm`). -/
def metricChangeBetweenDiffeomorph :
    TotalSpace F E ≃ₘ^n⟮IB.prod 𝓘(ℝ, F), IB.prod 𝓘(ℝ, F)⟯ TotalSpace F E where
  toFun p := ⟨p.proj, (h.inner p.proj).metricChangeBetween (k.inner p.proj) p.snd⟩
  invFun p := ⟨p.proj, (k.inner p.proj).metricChangeBetween (h.inner p.proj) p.snd⟩
  left_inv p := TotalSpace.ext rfl <| heq_of_eq <|
    ContinuousLinearMap.metricChangeBetween_apply_metricChangeBetween _ _
      (h.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner p.proj)
      (k.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner p.proj)
      p.snd
  right_inv p := TotalSpace.ext rfl <| heq_of_eq <|
    ContinuousLinearMap.metricChangeBetween_apply_metricChangeBetween _ _
      (k.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner p.proj)
      (h.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner p.proj)
      p.snd
  contMDiff_toFun := h.contMDiff_metricChangeBetween k
  contMDiff_invFun := k.contMDiff_metricChangeBetween h

/-- The underlying homeomorphism of the smooth canonical transport is the continuous one. -/
@[simp]
theorem toHomeomorph_metricChangeBetweenDiffeomorph :
    (h.metricChangeBetweenDiffeomorph k).toHomeomorph =
      h.toContinuousRiemannianMetric.metricChangeBetweenHomeomorph
        k.toContinuousRiemannianMetric :=
  Homeomorph.ext fun p ↦ by
    rw [Diffeomorph.coe_toHomeomorph,
      ContinuousRiemannianMetric.metricChangeBetweenHomeomorph_apply]
    rfl

-- As for `Bundle.ContinuousRiemannianMetric.metricChangeBetweenHomeomorph`, evaluation remains a
-- named rewrite rather than a `simp` lemma.
/-- The smooth canonical transport applies the canonical transport in each fibre. -/
theorem metricChangeBetweenDiffeomorph_apply (p : TotalSpace F E) :
    h.metricChangeBetweenDiffeomorph k p =
      ⟨p.proj, (h.inner p.proj).metricChangeBetween (k.inner p.proj) p.snd⟩ := (rfl)

/-- The inverse of the smooth canonical transport applies the transport with the two metrics
interchanged. -/
theorem metricChangeBetweenDiffeomorph_symm_apply (p : TotalSpace F E) :
    (h.metricChangeBetweenDiffeomorph k).symm p =
      ⟨p.proj, (k.inner p.proj).metricChangeBetween (h.inner p.proj) p.snd⟩ := (rfl)

/-- The smooth canonical transport preserves the projection to the base. -/
@[simp]
theorem proj_metricChangeBetweenDiffeomorph (p : TotalSpace F E) :
    (h.metricChangeBetweenDiffeomorph k p).proj = p.proj := (rfl)

/-- The inverse smooth canonical transport preserves the projection to the base. -/
@[simp]
theorem proj_metricChangeBetweenDiffeomorph_symm (p : TotalSpace F E) :
    ((h.metricChangeBetweenDiffeomorph k).symm p).proj = p.proj := (rfl)

/-- Inverting the smooth canonical transport interchanges its source and target metrics. -/
theorem metricChangeBetweenDiffeomorph_symm :
    (h.metricChangeBetweenDiffeomorph k).symm = k.metricChangeBetweenDiffeomorph h :=
  Diffeomorph.ext fun _ ↦ (rfl)

/-- The smooth canonical transport from a metric to itself is the identity. -/
@[simp]
theorem metricChangeBetweenDiffeomorph_self :
    h.metricChangeBetweenDiffeomorph h = Diffeomorph.refl (IB.prod 𝓘(ℝ, F)) (TotalSpace F E) n :=
  Diffeomorph.ext fun p ↦ by
    have hpos : IsStrictlyPositive (h.inner p.proj)♯ :=
      h.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner p.proj
    rw [metricChangeBetweenDiffeomorph_apply, ContinuousLinearMap.metricChangeBetween_self _ hpos]
    rfl

section Reference

variable [IsContMDiffRiemannianBundle IB n F E]

/-- If the given fibre inner products vary `C^n`, the canonical transport from them to a `C^n`
Riemannian metric `h`, the inverse square root of the Riesz operator of `h`, acts as a `C^n` map of
the total space. -/
theorem contMDiff_metricChangeTransport :
    ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n fun p : TotalSpace F E ↦
      (⟨p.proj, (h.inner p.proj).metricChangeTransport p.snd⟩ : TotalSpace F E) := by
  -- The transport from the reference inner product is the transport between two metrics.
  refine (((IsContMDiffRiemannianBundle.contMDiff_innerSL (I := IB) (n := n)
    |>.clm_bundle_metricChangeBetween h.contMDiff (fun _ ↦ by simp)
      h.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner).comp
        (contMDiff_proj E)).clm_bundle_apply contMDiff_id).congr fun p ↦ ?_
  simp

/-- If the given fibre inner products vary `C^n`, the square root of the Riesz operator of a `C^n`
Riemannian metric `h` acts as a `C^n` map of the total space. -/
theorem contMDiff_sqrt_continuousLinearMapOfBilin_inner :
    ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n fun p : TotalSpace F E ↦
      (⟨p.proj, CFC.sqrt (h.inner p.proj)♯ p.snd⟩ : TotalSpace F E) := by
  -- The square root is the inverse of the transport from the reference inner product, which is
  -- the transport from `h` back to the reference inner product.
  refine (((h.contMDiff.clm_bundle_metricChangeBetween
    (IsContMDiffRiemannianBundle.contMDiff_innerSL (I := IB) (n := n))
      h.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner
      fun _ ↦ by simp).comp (contMDiff_proj E)).clm_bundle_apply
        contMDiff_id).congr fun p ↦ ?_
  have hpos : IsStrictlyPositive (h.inner p.proj)♯ :=
    h.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner p.proj
  have hR : IsStrictlyPositive (innerSL ℝ : E p.proj →L[ℝ] E p.proj →L[ℝ] ℝ)♯ := by simp
  have hsqrt : CFC.sqrt (h.inner p.proj)♯ p.snd =
      (h.inner p.proj).metricChangeBetween (innerSL ℝ) p.snd := by
    rw [← ContinuousLinearMap.metricChangeEquiv_symm_apply hpos,
      ← ContinuousLinearMap.metricChangeBetweenEquiv_innerSL _ hR hpos,
      ContinuousLinearMap.metricChangeBetweenEquiv_symm,
      ContinuousLinearMap.metricChangeBetweenEquiv_apply]
  simp [hsqrt]

/-- **The canonical transport from the given fibre inner products to a `C^n` Riemannian metric**
`h`, as a `C^n` diffeomorphism of the total space over the identity of the base, when the given
inner products vary `C^n`. It applies the inverse square root of the Riesz operator of `h` in each
fibre, a fibrewise isometry from the given inner product to `h`, and its inverse applies the square
root. -/
def metricChangeDiffeomorph :
    TotalSpace F E ≃ₘ^n⟮IB.prod 𝓘(ℝ, F), IB.prod 𝓘(ℝ, F)⟯ TotalSpace F E where
  toFun p := ⟨p.proj, (h.inner p.proj).metricChangeTransport p.snd⟩
  invFun p := ⟨p.proj, CFC.sqrt (h.inner p.proj)♯ p.snd⟩
  left_inv p := TotalSpace.ext rfl <| heq_of_eq
    congr($(ContinuousLinearMap.sqrt_mul_metricChangeTransport
      (h.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner
        p.proj)) p.snd)
  right_inv p := TotalSpace.ext rfl <| heq_of_eq
    congr($(ContinuousLinearMap.metricChangeTransport_mul_sqrt
      (h.toContinuousRiemannianMetric.isStrictlyPositive_continuousLinearMapOfBilin_inner
        p.proj)) p.snd)
  contMDiff_toFun := h.contMDiff_metricChangeTransport
  contMDiff_invFun := h.contMDiff_sqrt_continuousLinearMapOfBilin_inner

/-- The smooth metric change applies the metric change transport of `h` in each fibre. -/
@[simp]
theorem metricChangeDiffeomorph_apply (p : TotalSpace F E) :
    h.metricChangeDiffeomorph p = ⟨p.proj, (h.inner p.proj).metricChangeTransport p.snd⟩ := (rfl)

/-- The inverse of the smooth metric change applies the square root of the Riesz operator of `h`
in each fibre. -/
@[simp]
theorem metricChangeDiffeomorph_symm_apply (p : TotalSpace F E) :
    h.metricChangeDiffeomorph.symm p = ⟨p.proj, CFC.sqrt (h.inner p.proj)♯ p.snd⟩ := (rfl)

/-- The smooth metric change preserves the projection to the base. -/
theorem proj_metricChangeDiffeomorph (p : TotalSpace F E) :
    (h.metricChangeDiffeomorph p).proj = p.proj := (rfl)

/-- The inverse smooth metric change preserves the projection to the base. -/
theorem proj_metricChangeDiffeomorph_symm (p : TotalSpace F E) :
    (h.metricChangeDiffeomorph.symm p).proj = p.proj := (rfl)

/-- The underlying homeomorphism of the smooth metric change is the continuous one. The instance
`IsContinuousRiemannianBundle F E` that the continuous one is stated with follows from
`IsContMDiffRiemannianBundle IB n F E`
(`IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle`), which is not an instance
because `IB` and `n` do not appear in its conclusion. -/
@[simp]
theorem toHomeomorph_metricChangeDiffeomorph [IsContinuousRiemannianBundle F E] :
    h.metricChangeDiffeomorph.toHomeomorph =
      h.toContinuousRiemannianMetric.metricChangeHomeomorph :=
  Homeomorph.ext fun p ↦ by
    rw [Diffeomorph.coe_toHomeomorph, ContinuousRiemannianMetric.metricChangeHomeomorph_apply]
    rfl

end Reference

end Bundle.ContMDiffRiemannianMetric
