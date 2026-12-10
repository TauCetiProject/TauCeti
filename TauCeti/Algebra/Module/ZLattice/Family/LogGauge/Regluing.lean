/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Family.LogGauge.Diffeomorph
public import TauCeti.Geometry.Manifold.Gluing.Regluing

/-!
# Regluing a cyclic quotient: the logarithmic transform

Let `P : D_t → (Λ →ₗ[ℤ] E)` be a `C^n` family of full lattices over the disc `D_t` of radius
`r ^ m`, `r > 0`, with family of tori `Y = (D_t × E)/Λ` and central fibre `Y₀ = {t = 0}`. Fix
`l : Λ` such that the normalized pure translation action of the `m`-th roots of unity on the
pulled-back family `X = (D_z × E)/Λ` is free, and let `Q = X / C_m` be the cyclic quotient, with
central fibre `F = {t = 0}`. The logarithmic gauge `G : Q* ≃ Y*`
(`TauCeti.torusFamilyLogGaugeDiffeomorph`) identifies the punctured parts over `D_t*`.

Let `M` be a `C^n` manifold, modelled like `Y` on `ℂ × E`, containing `Y` as an open subset: an
injective `C^n` local diffeomorphism `ι : Y → M`, an open embedding. The *logarithmic transform*
of `M` along `Y₀` removes `ι(Y₀)` from `M` and glues in `Q`, identifying each `q ∈ Q*` with
`ι (G q)`. It is the gluing (`OpenPartialHomeomorph.glueData`) of `M \ ι(Y₀)` and `Q` along the
partial diffeomorphism `TauCeti.torusFamilyLogTransformPartialDiffeomorph`, the regluing map
`TauCeti.regluingPartialDiffeomorph` of `ι` and `G`. The image `ι(Y₀)` is closed because `Y₀` is
compact (`TauCeti.isClosed_image_setOf_torusFamilyProjection_eq_zero`).

The result is a `C^n` manifold for the glued atlas, with `M \ ι(Y₀)` and `Q` as open pieces
(`TauCeti.isManifold_torusFamilyLogTransform`); for holomorphic periods and `n = ω` it is a
complex manifold. It is Hausdorff when `M` is (`TauCeti.t2Space_torusFamilyLogTransform`): the
projection of `Y` to the disc is proper, so points of `Q` near `F` are identified only with points
of `M` near the compact set `ι(Y₀)`, which has been removed. Outside `M \ ι(Y₀)` the glued
manifold is exactly the central fibre `F` of `Q`
(`TauCeti.bijOn_glueInr_torusFamilyLogTransform`): the transform replaces `Y₀` by the multiple
fibre `F`. The period family keeps varying throughout.

## Main definitions

* `TauCeti.torusFamilyLogTransformPartialDiffeomorph`: the regluing map `Q ⇀ M \ ι(Y₀)`,
  `[[z, e]] ↦ ι [z ^ m, e - (log z / 2πi) • P (z ^ m) l]` on `Q*`; its glue data define the
  logarithmic transform.

## Main results

* `TauCeti.isClosed_image_setOf_torusFamilyProjection_eq_zero`: the image of the central fibre is
  closed.
* `TauCeti.torusFamilyLogTransformPartialDiffeomorph_source`,
  `TauCeti.coe_torusFamilyLogTransformPartialDiffeomorph_mk`: the regluing map is defined on `Q*`,
  by the logarithmic gauge.
* `TauCeti.isManifold_torusFamilyLogTransform`: the logarithmic transform is a `C^n` manifold.
* `TauCeti.t2Space_torusFamilyLogTransform`: it is Hausdorff when `M` is.
* `TauCeti.bijOn_glueInr_torusFamilyLogTransform`: outside `M \ ι(Y₀)` it is the central fibre of
  `Q`.

## References

* W. P. Barth, K. Hulek, C. A. M. Peters, A. Van de Ven, *Compact Complex Surfaces*, second
  edition, Springer (2004), Chapter V, section *Logarithmic transformations*.
* F. Bogomolov, Yu. Tschinkel, *Special elliptic fibrations*, §3, arXiv:math/0303044, for the
  extension of the punctured quotient to the logarithmic transform of an elliptic fibration.
-/

public section

open MulAction Set Function TopologicalSpace Metric Complex
open scoped Manifold ContDiff Real

namespace TauCeti

universe u

/-- **The image of the central fibre is closed.** For a continuous family of full lattices over
the disc of radius `r ^ m`, the central fibre `{t = 0}` of the family of tori is compact, the fibre
of a proper projection. So its image under a continuous map to a Hausdorff space is closed. -/
theorem isClosed_image_setOf_torusFamilyProjection_eq_zero {m : ℕ} {r : ℝ} {Λ : Type*}
    [AddCommGroup Λ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E)
    [∀ t, DiscreteTopology (LinearMap.range (P t))] [∀ t, IsZLattice ℝ (LinearMap.range (P t))]
    (hcont : ∀ l, Continuous fun t ↦ P t l) (hinj : ∀ t, Injective (P t))
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {ι : letI := periodAddAction P
      AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E) → M}
    (hι : Continuous ι) :
    letI := periodAddAction P
    IsClosed (ι '' {y | ((torusFamilyProjection P y : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) = 0}) := by
  let _ := periodAddAction P
  have hs : ({t : Metric.ball (0 : ℂ) (r ^ m) | (t : ℂ) = 0}).Subsingleton :=
    fun s hs t ht ↦ Subtype.ext (hs.trans ht.symm)
  exact (((isProperMap_torusFamilyProjection P hcont hinj).isCompact_preimage
    hs.isCompact).image hι).isClosed

variable {m : ℕ} [NeZero m] {r : ℝ} {Λ : Type*} [AddCommGroup Λ]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E) (l : Λ) (hr : 0 < r) {n : ℕ∞ω}
  (hP : ∀ l, ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) n fun t ↦ P t l)
  [∀ t, DiscreteTopology (LinearMap.range (P t))]
  [∀ t, IsZLattice ℝ (LinearMap.range (P t))]
  (hinj : ∀ t, Injective (P t))
  (hfree : letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    IsCancelSMul (rootsOfUnity m ℂ) (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)))
  {M : Type u} [TopologicalSpace M] [ChartedSpace (ModelProd ℂ E) M] [T2Space M]
  (ι : letI := periodAddAction P
    AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E) → M)
  (hι : letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    IsLocalDiffeomorph (𝓘(ℂ).prod 𝓘(ℂ, E)) (𝓘(ℂ).prod 𝓘(ℂ, E)) n ι)
  (hιinj : Injective ι)

omit [FiniteDimensional ℂ E] [∀ t, DiscreteTopology (LinearMap.range (P t))]
  [∀ t, IsZLattice ℝ (LinearMap.range (P t))] in
include hr in
/-- The punctured part `Q* = {t ≠ 0}` of the cyclic quotient is nonempty over a disc of positive
radius: it contains the class of `(r / 2, 0)`. -/
private theorem nonempty_torusFamilyCyclicQuotient_ne_zero :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    Nonempty {q : orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) //
      torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
        (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
        (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
        (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
        (logTranslationSection_mul P l) q ≠ 0} := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  have hz : ((r / 2 : ℝ) : ℂ) ∈ rootsOfUnityBall m r := by
    rw [mem_rootsOfUnityBall, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  refine ⟨⟨Quotient.mk _ (Quotient.mk _ (⟨_, hz⟩, 0)), ?_⟩⟩
  rw [torusFamilyCyclicQuotientProjection_mk, torusFamilyProjection_mk]
  exact pow_ne_zero m (by simp [hr.ne'])

include hP hinj in
/-- The cyclic quotient `Q` of the pulled-back family by the normalized pure translation action is
Hausdorff. -/
private theorem t2Space_logTranslationQuotient :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    T2Space (orbitRel.Quotient (rootsOfUnity m ℂ)
      (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  have hcont' : ∀ l, Continuous fun z ↦ powPullbackPeriod m r P z l :=
    fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous
  let _ := torusFamilyChartedSpace (H := ℂ) (powPullbackPeriod m r P) hcont'
    (fun z ↦ powPullbackPeriod_injective P z (hinj _))
  have := continuousConstVAdd_periodAddAction (powPullbackPeriod m r P) hcont'
  have := t2Space_torusFamily (powPullbackPeriod m r P) hcont'
    (fun z ↦ powPullbackPeriod_injective P z (hinj _))
  have := (AddAction.isOpenQuotientMap_quotientMk (Γ := Λ)
    (T := rootsOfUnityBall m r × E)).locallyCompactSpace
  have := properlyDiscontinuousSMul_torusFamilyAffineMulAction (fun _ _ ↦ AddMonoidHom.id E)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
    (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
    (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
    (logTranslationSection_mul P l)
  have := continuousConstSMul_torusFamilyAffineMulAction (fun _ _ ↦ AddMonoidHom.id E)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
    (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
    (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
    (logTranslationSection_mul P l) hcont' (fun _ ↦ continuous_snd)
    fun ζ ↦ (contMDiff_logTranslationSection P hP hinj l ζ).continuous
  infer_instance

/-- **The regluing map of the logarithmic transform.** For a `C^n` family of full lattices `P` over
the disc of radius `r ^ m`, `r > 0`, with family of tori `Y` and central fibre `Y₀ = {t = 0}`,
`l : Λ` whose normalized pure translation action on the pulled-back family `X` is free, and an
injective `C^n` local diffeomorphism `ι : Y → M`, this is the partial diffeomorphism from the cyclic
quotient `Q = X / C_m` to `M \ ι(Y₀)` defined on `Q* = {t ≠ 0}` by the logarithmic gauge followed
by `ι`. Gluing along it (`OpenPartialHomeomorph.glueData` of its underlying open partial
homeomorphism) is the logarithmic transform of `M` along `Y₀`: `ι(Y₀)` is removed and `Q` glued in.
For holomorphic periods and `n = ω` its pieces are glued biholomorphically. -/
noncomputable def torusFamilyLogTransformPartialDiffeomorph :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := torusFamilyChartedSpace (H := ℂ) (powPullbackPeriod m r P)
      (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous)
      (fun z ↦ powPullbackPeriod_injective P z (hinj _))
    letI := logTranslationMulAction P l
    letI := torusFamilyAffineQuotientChartedSpace (H := ℂ) (powPullbackPeriod m r P)
      (fun z ↦ powPullbackPeriod_injective P z (hinj _)) (fun _ _ ↦ AddMonoidHom.id E)
      (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
      (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (logTranslationSection_mul P l)
      (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous) (fun _ ↦ continuous_snd)
      (fun ζ ↦ (contMDiff_logTranslationSection P hP hinj l ζ).continuous) hfree
    PartialDiffeomorph (𝓘(ℂ).prod 𝓘(ℂ, E)) (𝓘(ℂ).prod 𝓘(ℂ, E))
      (orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)))
      (⟨ι '' {y | ((torusFamilyProjection P y : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) = 0},
        isClosed_image_setOf_torusFamilyProjection_eq_zero P (fun l ↦ (hP l).continuous) hinj
          hι.contMDiff.continuous⟩ : Closeds M).compl n :=
  letI := periodAddAction P
  letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
  letI := periodAddAction (powPullbackPeriod m r P)
  letI := torusFamilyChartedSpace (H := ℂ) (powPullbackPeriod m r P)
    (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _))
  letI := logTranslationMulAction P l
  letI := torusFamilyAffineQuotientChartedSpace (H := ℂ) (powPullbackPeriod m r P)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _)) (fun _ _ ↦ AddMonoidHom.id E)
    (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
    (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (logTranslationSection_mul P l)
    (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous) (fun _ ↦ continuous_snd)
    (fun ζ ↦ (contMDiff_logTranslationSection P hP hinj l ζ).continuous) hfree
  haveI := nonempty_torusFamilyCyclicQuotient_ne_zero P l hr
  regluingPartialDiffeomorph
    (V := (⟨{q | torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
          (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
          (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
          (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
          (logTranslationSection_mul P l) q ≠ 0},
      isOpen_ne_fun (continuous_torusFamilyCyclicQuotientProjection
        (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
        (powPullbackPeriod m r P) (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ)
        (powPullbackPeriod_smul_apply P) (logTranslationSection P l)
        (torusFamilyProjection_logTranslationSection P l) (logTranslationSection_mul P l))
        continuous_const⟩ : Opens _))
    (U := (⟨{y | ((torusFamilyProjection P y : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0},
      isOpen_ne_fun (continuous_subtypeVal.comp (continuous_torusFamilyProjection P))
        continuous_const⟩ : Opens _))
    (hι.isLocalDiffeomorphOn _) hιinj.injOn (torusFamilyLogGaugeDiffeomorph P l hr.le hP hinj hfree)
    _ fun _ hy ⟨_, hy', hyy'⟩ ↦ hy (hιinj hyy' ▸ hy')

/-- The regluing map of the logarithmic transform is defined exactly on the punctured part
`Q* = {t ≠ 0}` of the cyclic quotient. -/
theorem torusFamilyLogTransformPartialDiffeomorph_source :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := torusFamilyChartedSpace (H := ℂ) (powPullbackPeriod m r P)
      (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous)
      (fun z ↦ powPullbackPeriod_injective P z (hinj _))
    letI := logTranslationMulAction P l
    letI := torusFamilyAffineQuotientChartedSpace (H := ℂ) (powPullbackPeriod m r P)
      (fun z ↦ powPullbackPeriod_injective P z (hinj _)) (fun _ _ ↦ AddMonoidHom.id E)
      (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
      (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (logTranslationSection_mul P l)
      (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous) (fun _ ↦ continuous_snd)
      (fun ζ ↦ (contMDiff_logTranslationSection P hP hinj l ζ).continuous) hfree
    (torusFamilyLogTransformPartialDiffeomorph P l hr hP hinj hfree ι hι hιinj).source =
      {q | torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
        (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
        (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
        (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
        (logTranslationSection_mul P l) q ≠ 0} :=
  letI := periodAddAction P
  letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
  letI := periodAddAction (powPullbackPeriod m r P)
  letI := torusFamilyChartedSpace (H := ℂ) (powPullbackPeriod m r P)
    (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _))
  letI := logTranslationMulAction P l
  letI := torusFamilyAffineQuotientChartedSpace (H := ℂ) (powPullbackPeriod m r P)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _)) (fun _ _ ↦ AddMonoidHom.id E)
    (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
    (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (logTranslationSection_mul P l)
    (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous) (fun _ ↦ continuous_snd)
    (fun ζ ↦ (contMDiff_logTranslationSection P hP hinj l ζ).continuous) hfree
  haveI := nonempty_torusFamilyCyclicQuotient_ne_zero P l hr
  regluingPartialDiffeomorph_source _ _ _ _ _

/-- **The regluing map on representatives.** On the class of a point `(z, e)` with `z ≠ 0`, the
regluing map of the logarithmic transform is the logarithmic gauge followed by `ι`: it sends
`[[z, e]]` to `ι [z ^ m, e - (log z / 2πi) • P (z ^ m) l]`. -/
theorem coe_torusFamilyLogTransformPartialDiffeomorph_mk {z : rootsOfUnityBall m r}
    (hz : (z : ℂ) ≠ 0) (e : E) :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := torusFamilyChartedSpace (H := ℂ) (powPullbackPeriod m r P)
      (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous)
      (fun z ↦ powPullbackPeriod_injective P z (hinj _))
    letI := logTranslationMulAction P l
    letI := torusFamilyAffineQuotientChartedSpace (H := ℂ) (powPullbackPeriod m r P)
      (fun z ↦ powPullbackPeriod_injective P z (hinj _)) (fun _ _ ↦ AddMonoidHom.id E)
      (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
      (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (logTranslationSection_mul P l)
      (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous) (fun _ ↦ continuous_snd)
      (fun ζ ↦ (contMDiff_logTranslationSection P hP hinj l ζ).continuous) hfree
    (torusFamilyLogTransformPartialDiffeomorph P l hr hP hinj hfree ι hι hιinj
        (Quotient.mk _ (Quotient.mk _ (z, e))) : M) =
      ι (Quotient.mk _ (rootsOfUnityBall.powMap m r z,
        e - (log (z : ℂ) / (2 * π * I)) • P (rootsOfUnityBall.powMap m r z) l)) := by
  let _ := periodAddAction P
  let _ := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := torusFamilyChartedSpace (H := ℂ) (powPullbackPeriod m r P)
    (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _))
  let _ := logTranslationMulAction P l
  let _ := torusFamilyAffineQuotientChartedSpace (H := ℂ) (powPullbackPeriod m r P)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _)) (fun _ _ ↦ AddMonoidHom.id E)
    (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
    (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (logTranslationSection_mul P l)
    (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous) (fun _ ↦ continuous_snd)
    (fun ζ ↦ (contMDiff_logTranslationSection P hP hinj l ζ).continuous) hfree
  have := nonempty_torusFamilyCyclicQuotient_ne_zero P l hr
  have hq : torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
      (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
      (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
      (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
      (logTranslationSection_mul P l)
      (Quotient.mk _ (Quotient.mk _ (z, e))) ≠ 0 := by
    rw [torusFamilyCyclicQuotientProjection_mk, torusFamilyProjection_mk]
    exact pow_ne_zero m hz
  exact (coe_regluingPartialDiffeomorph_apply _ _ _ _ _ ⟨_, hq⟩).trans (congrArg ι
    ((torusFamilyLogGaugeDiffeomorph_mk P l hr.le hP hinj hfree _ hq).trans
      (torusFamilyLogGauge_mk P l z e)))

/-- **The logarithmic transform is a manifold.** If `M` is a `C^n` manifold, the logarithmic
transform of `M` along the central fibre of `Y`, the gluing of `M \ ι(Y₀)` and the cyclic quotient
`Q` along `TauCeti.torusFamilyLogTransformPartialDiffeomorph`, is a `C^n` manifold for the glued
atlas. For holomorphic periods and `n = ω` it is a complex manifold. -/
theorem isManifold_torusFamilyLogTransform [IsManifold (𝓘(ℂ).prod 𝓘(ℂ, E)) n M] :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := torusFamilyChartedSpace (H := ℂ) (powPullbackPeriod m r P)
      (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous)
      (fun z ↦ powPullbackPeriod_injective P z (hinj _))
    letI := logTranslationMulAction P l
    letI := torusFamilyAffineQuotientChartedSpace (H := ℂ) (powPullbackPeriod m r P)
      (fun z ↦ powPullbackPeriod_injective P z (hinj _)) (fun _ _ ↦ AddMonoidHom.id E)
      (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
      (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (logTranslationSection_mul P l)
      (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous) (fun _ ↦ continuous_snd)
      (fun ζ ↦ (contMDiff_logTranslationSection P hP hinj l ζ).continuous) hfree
    letI := (torusFamilyLogTransformPartialDiffeomorph P l hr hP hinj hfree ι hι hιinj)
      |>.toOpenPartialHomeomorph.glueData.chartedSpace (ModelProd ℂ E)
    IsManifold (𝓘(ℂ).prod 𝓘(ℂ, E)) n
      (torusFamilyLogTransformPartialDiffeomorph P l hr hP hinj hfree ι hι hιinj
        |>.toOpenPartialHomeomorph.glueData.toGlueData.glued) := by
  let _ := periodAddAction P
  let _ := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := torusFamilyChartedSpace (H := ℂ) (powPullbackPeriod m r P)
    (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _))
  let _ := logTranslationMulAction P l
  let _ := torusFamilyAffineQuotientChartedSpace (H := ℂ) (powPullbackPeriod m r P)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _)) (fun _ _ ↦ AddMonoidHom.id E)
    (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
    (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (logTranslationSection_mul P l)
    (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous) (fun _ ↦ continuous_snd)
    (fun ζ ↦ (contMDiff_logTranslationSection P hP hinj l ζ).continuous) hfree
  have := isManifold_torusFamilyAffineQuotient (powPullbackPeriod m r P)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _))
    (fun l ↦ contMDiff_powPullbackPeriod P (hP l)) (fun _ _ ↦ AddMonoidHom.id E)
    (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
    (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (logTranslationSection_mul P l)
    (fun _ ↦ contMDiff_snd) (contMDiff_logTranslationSection P hP hinj l) hfree
  exact PartialDiffeomorph.isManifold_glueData _

/-- **The logarithmic transform is Hausdorff.** If `M` is Hausdorff, so is the logarithmic
transform of `M` along the central fibre of `Y`. The projection of `Y` to the disc is proper, so
points of `Q` near its central fibre are identified only with points of `M` near the compact image
`ι(Y₀)`, which has been removed. -/
theorem t2Space_torusFamilyLogTransform :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := torusFamilyChartedSpace (H := ℂ) (powPullbackPeriod m r P)
      (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous)
      (fun z ↦ powPullbackPeriod_injective P z (hinj _))
    letI := logTranslationMulAction P l
    letI := torusFamilyAffineQuotientChartedSpace (H := ℂ) (powPullbackPeriod m r P)
      (fun z ↦ powPullbackPeriod_injective P z (hinj _)) (fun _ _ ↦ AddMonoidHom.id E)
      (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
      (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (logTranslationSection_mul P l)
      (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous) (fun _ ↦ continuous_snd)
      (fun ζ ↦ (contMDiff_logTranslationSection P hP hinj l ζ).continuous) hfree
    T2Space (torusFamilyLogTransformPartialDiffeomorph P l hr hP hinj hfree ι hι hιinj
      |>.toOpenPartialHomeomorph.glueData.toGlueData.glued) := by
  let _ := periodAddAction P
  let _ := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := torusFamilyChartedSpace (H := ℂ) (powPullbackPeriod m r P)
    (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _))
  let _ := logTranslationMulAction P l
  let _ := torusFamilyAffineQuotientChartedSpace (H := ℂ) (powPullbackPeriod m r P)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _)) (fun _ _ ↦ AddMonoidHom.id E)
    (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
    (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (logTranslationSection_mul P l)
    (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous) (fun _ ↦ continuous_snd)
    (fun ζ ↦ (contMDiff_logTranslationSection P hP hinj l ζ).continuous) hfree
  have := t2Space_logTranslationQuotient P l hP hinj
  have := nonempty_torusFamilyCyclicQuotient_ne_zero P l hr
  -- The closed sublevels `‖t‖ ≤ ε` of the family `Y` are compact for `ε < r ^ m`.
  have hε : 0 < r ^ m / 2 := by positivity
  have hK : IsCompact
      ((fun t : Metric.ball (0 : ℂ) (r ^ m) ↦ (t : ℂ)) ⁻¹' closedBall 0 (r ^ m / 2)) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 (closedBall_subset_ball (by linarith))]
    exact isCompact_closedBall 0 _
  exact t2Space_regluing _ _ _ _ _ hι.contMDiff.continuous
    (p := fun y ↦ ((torusFamilyProjection P y : Metric.ball (0 : ℂ) (r ^ m)) : ℂ))
    (continuous_subtypeVal.comp (continuous_torusFamilyProjection P))
    (continuous_torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E)
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
      (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
      (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
      (logTranslationSection_mul P l))
    (fun _ hq ↦ not_not.1 hq)
    (coe_torusFamilyProjection_torusFamilyLogGaugeDiffeomorph P l hr.le hP hinj hfree)
    (fun y hy ↦ ⟨y, hy, rfl⟩) hε
    ((isProperMap_torusFamilyProjection P (fun l ↦ (hP l).continuous) hinj).isCompact_preimage hK)
    hιinj.injOn

/-- **The logarithmic transform replaces the central fibre.** Outside the open piece
`M \ ι(Y₀)`, the logarithmic transform consists exactly of the central fibre `{t = 0}` of the
cyclic quotient `Q`: the canonical map of `Q` is a bijection from it onto the complement of the
image of `M \ ι(Y₀)`. -/
theorem bijOn_glueInr_torusFamilyLogTransform :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := torusFamilyChartedSpace (H := ℂ) (powPullbackPeriod m r P)
      (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous)
      (fun z ↦ powPullbackPeriod_injective P z (hinj _))
    letI := logTranslationMulAction P l
    letI := torusFamilyAffineQuotientChartedSpace (H := ℂ) (powPullbackPeriod m r P)
      (fun z ↦ powPullbackPeriod_injective P z (hinj _)) (fun _ _ ↦ AddMonoidHom.id E)
      (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
      (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (logTranslationSection_mul P l)
      (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous) (fun _ ↦ continuous_snd)
      (fun ζ ↦ (contMDiff_logTranslationSection P hP hinj l ζ).continuous) hfree
    BijOn ((torusFamilyLogTransformPartialDiffeomorph P l hr hP hinj hfree ι hι hιinj)
        |>.toOpenPartialHomeomorph.glueInr)
      {q | torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
        (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
        (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
        (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
        (logTranslationSection_mul P l) q = 0}
      (range ((torusFamilyLogTransformPartialDiffeomorph P l hr hP hinj hfree ι hι hιinj)
        |>.toOpenPartialHomeomorph.glueInl))ᶜ := by
  let _ := periodAddAction P
  let _ := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := torusFamilyChartedSpace (H := ℂ) (powPullbackPeriod m r P)
    (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _))
  let _ := logTranslationMulAction P l
  let _ := torusFamilyAffineQuotientChartedSpace (H := ℂ) (powPullbackPeriod m r P)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _)) (fun _ _ ↦ AddMonoidHom.id E)
    (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
    (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (logTranslationSection_mul P l)
    (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous) (fun _ ↦ continuous_snd)
    (fun ζ ↦ (contMDiff_logTranslationSection P hP hinj l ζ).continuous) hfree
  have h := (torusFamilyLogTransformPartialDiffeomorph P l hr hP hinj hfree ι hι hιinj)
    |>.toOpenPartialHomeomorph.bijOn_glueInr_compl_source
  convert h using 1
  rw [PartialDiffeomorph.toOpenPartialHomeomorph_source,
    torusFamilyLogTransformPartialDiffeomorph_source]
  ext q
  simp

end TauCeti
