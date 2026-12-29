/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.FamilyVariation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic

/-!
# Tangent vectors moved by a family

For a family `Φ t` which is jointly `C²` at `(t₀, x)`, the local bundle coordinates of
`dΦ_t(x) v` along `t ↦ Φ t x` are differentiable at `t₀`
(`TauCeti.differentiableAt_sectionCoord_mfderiv_family`), so `t ↦ dΦ_t(x) v` is differentiable at
`t₀` as a curve in `TN` (`TauCeti.mdifferentiableAt_mfderiv_family`). For a torsion-free
connection, the covariant derivative of `t ↦ dΦ_t(x) v` at `t₀` is the covariant derivative `∇_v X`
of the variation field `X` along `Φ t₀` (`TauCeti.alongCurve_mfderiv_family`). Both are read using a
transverse curve through the interior point `x`.
-/

public section

open Bundle Function TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {Φ : ℝ → M → N} {t₀ : ℝ} {x : M}

variable [IsManifold I 2 M] [IsManifold J 2 N]

/-- The coordinate reading of `t ↦ dΦ_t v` along `t ↦ Φ t x` is differentiable at `t₀`. -/
theorem differentiableAt_sectionCoord_mfderiv_family
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) J 2 (uncurry Φ) (t₀, x)) (hx : I.IsInteriorPoint x)
    (v : TangentSpace I x) (y : N) (hy : Φ t₀ x ∈ (trivializationAt F (TangentSpace J) y).baseSet) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := F) (fun t ↦ Φ t x)
      (fun t ↦ mfderiv I J (Φ t) x v) y) t₀ := by
  obtain ⟨c, hc0, hc, hcv⟩ := exists_contMDiffAt_curveVelocity_eq (n := 2) x hx v (0 : ℝ)
  subst hc0 hcv
  have hc1 : MDifferentiableAt 𝓘(ℝ, ℝ) I c 0 := hc.mdifferentiableAt (by norm_num)
  have hσ := contMDiffAt_surface_family hΦ hc
  have hd := ContMDiffAt.differentiableAt_sectionCoord_curveVelocity_snd
    (f := fun t s ↦ Φ t (c s)) hσ hy
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_mfderiv_family_apply_curveVelocity hΦ two_ne_zero hc1] with t ht
  simp only [sectionCoord_apply, ht]

/-- For a family which is `C²` at `(t₀, x)`, with `x` an interior point, the field `t ↦ dΦ_t v`
along `t ↦ Φ t x` is differentiable at `t₀`, as a curve in `TN`. -/
theorem mdifferentiableAt_mfderiv_family
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) J 2 (uncurry Φ) (t₀, x)) (hx : I.IsInteriorPoint x)
    (v : TangentSpace I x) :
    MDifferentiableAt 𝓘(ℝ, ℝ) J.tangent
      (fun t ↦ (⟨Φ t x, mfderiv I J (Φ t) x v⟩ : TangentBundle J N)) t₀ := by
  have hbase := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (Φ t₀ x)
  exact (mdifferentiableAt_sectionCoord_iff (F := F) (fun t ↦ Φ t x)
    (fun t ↦ mfderiv I J (Φ t) x v)
    ((hΦ.comp t₀ (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt two_ne_zero)
    hbase).1 (differentiableAt_sectionCoord_mfderiv_family hΦ hx v (Φ t₀ x) hbase).mdifferentiableAt

variable [FiniteDimensional ℝ F] {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}

/-- **The `t`-derivative of `dΦ_t v`.** For a family which is `C²` at `(t₀, x)`, with `x` an
interior point, and a torsion-free connection on `N`, the covariant derivative of
`t ↦ dΦ_t v` along `t ↦ Φ t x` at `t₀` is the covariant derivative `∇_v X` of the variation field
along `Φ t₀`. -/
theorem alongCurve_mfderiv_family (ht : cov.IsTorsionFree)
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) J 2 (uncurry Φ) (t₀, x)) (hx : I.IsInteriorPoint x)
    (v : TangentSpace I x) :
    CovariantDerivative.alongCurve cov (fun t ↦ Φ t x) (fun t ↦ mfderiv I J (Φ t) x v) t₀ =
      cov.alongMap I (Φ t₀) (familyVariationField J Φ t₀) x v := by
  obtain ⟨c, hc0, hc, hcv⟩ := exists_contMDiffAt_curveVelocity_eq (n := 2) x hx v (0 : ℝ)
  subst hc0 hcv
  have hc1 : MDifferentiableAt 𝓘(ℝ, ℝ) I c 0 := hc.mdifferentiableAt (by norm_num)
  have hσ := contMDiffAt_surface_family hΦ hc
  have hfield : CovariantDerivative.alongCurve cov (fun t ↦ Φ t (c 0))
      (fun t ↦ mfderiv I J (Φ t) (c 0) (curveVelocity I c 0)) t₀ =
      CovariantDerivative.alongCurve cov (fun t ↦ Φ t (c 0))
      (fun t ↦ curveVelocity J (fun s ↦ Φ t (c s)) 0) t₀ :=
    CovariantDerivative.alongCurve_congr cov _ _
      (eventually_mfderiv_family_apply_curveVelocity hΦ two_ne_zero hc1)
  rw [hfield]
  have : IsManifold J (minSmoothness ℝ 2) N := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hcomm := CovariantDerivative.alongCurve_curveVelocity_comm
    (f := fun t s ↦ Φ t (c s)) (u := t₀) (v := (0 : ℝ)) cov ht
    (by rwa [minSmoothness_of_isRCLikeNormedField])
  rw [← hcomm]
  have hX := (contMDiffAt_familyVariationField (Φ := Φ) (t₀ := t₀) (x := c 0) (m := 1) hΦ
    (by norm_num)).mdifferentiableAt one_ne_zero
  have h := (CovariantDerivative.alongMap_curveVelocity (Φ t₀) cov (familyVariationField J Φ t₀)
    hc1 hX).symm
  simp only [familyVariationField_def] at h ⊢
  exact h

end TauCeti
