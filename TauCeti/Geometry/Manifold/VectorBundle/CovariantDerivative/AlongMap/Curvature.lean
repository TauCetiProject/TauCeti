/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Curvature of covariant differentiation along a map

Let `f : M → N` be a map and `∇` a smooth covariant derivative on the tangent bundle of `N`. For a
tangent field `V` along `f` and vector fields `X`, `Y` on `M`, `∇_Y V : y ↦ ∇_{Y y} V` is again a
field along `f` (`CovariantDerivative.alongMap`). The commutator of two such derivatives is the
curvature of `N` evaluated on the images of `X` and `Y`:

`∇_X ∇_Y V - ∇_Y ∇_X V - ∇_[X, Y] V = R(df X, df Y) V`.

No metric or torsion hypothesis is needed, and `f` need not be an immersion. This is the identity
behind the Gauss, Codazzi and Ricci equations of an immersion, and it specializes to the
parametrized-surface identity `CovariantDerivative.alongCurve_alongCurve_sub_alongCurve_alongCurve`.

The proof reads everything in the chart of `N` at `f x`. With `w` and `φ` the chart readings of
`V` and of `f`, and `Γ` the Christoffel map of the chart, `∇_Y V` reads as
`dw(Y) + Γ(w, dφ(Y))` near `x` (`CovariantDerivative.alongMap_apply_of_mem_baseSet`).
Differentiating once more along `X` and antisymmetrizing, the second derivatives of `w` and `φ`
give the bracket term (`mvfderiv_mlieBracket`), the mixed terms `Γ(dw(X), dφ(Y))` cancel, and the
remaining terms are the chart formula for the curvature tensor
(`CovariantDerivative.curvatureTensor_symm_trivializationAt`).

## Main results

* `CovariantDerivative.alongMap_alongMap_sub_alongMap_alongMap`: the commutator of covariant
  derivatives along a map is the pulled-back curvature.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 7 (the curvature convention `R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`).
-/

public section

open Bundle Filter Module Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

open TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  (cov : _root_.CovariantDerivative J F (TangentSpace J : N → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  {f : M → N} {V : Π y : M, TangentSpace J (f y)} {x : M}

omit [T2Space N] [ContMDiffCovariantDerivative cov ∞] in
/-- Near `x`, the covariant derivative of `V` along `f` in the direction of a field `Y`, read in
the chart of `N` at `f x`, is `dw(Y) + Γ(w, dφ(Y))`. -/
private theorem sectionCoord_alongMap_eventuallyEq
    (hV : ContMDiffAt I J.tangent 2 (fun y ↦ TotalSpace.mk' F (f y) (V y)) x)
    (Y : Π y : M, TangentSpace I y) :
    letI e := trivializationAt F (TangentSpace J) (f x)
    letI Γ := christoffelMap (e := e) (finBasis ℝ F) (cov.isCovariantDerivativeOn (s := e.baseSet))
    letI w := sectionCoord ℝ (F := F) f V (f x)
    sectionCoord ℝ (F := F) f (fun y ↦ cov.alongMap I f V y (Y y)) (f x) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I w y (Y y) +
        Γ (f y) (w y) (mvfderiv I (extChartAt J (f x) ∘ f) y (Y y)) := by
  let e := trivializationAt F (TangentSpace J) (f x)
  have he : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have hf : ContMDiffAt I J 2 f x :=
    (Bundle.contMDiffAt_proj (IB := J) (F := F) (TangentSpace J)).comp x hV
  have hV₁ := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
    (hV.of_le (by norm_num))
  filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he), hV₁]
    with y hy hVy
  rw [sectionCoord_apply,
    cov.alongMap_apply_of_mem_baseSet (hVy.mdifferentiableAt one_ne_zero) hy,
    e.continuousLinearMapAt_symmL hy]

omit [IsManifold I 2 M] [FiniteDimensional ℝ F] [T2Space N] [IsManifold J ∞ N]
  [ContMDiffCovariantDerivative cov ∞] in
/-- The product and chain rules for `y ↦ Γ (f y) (w y) (ψ y)`. -/
private theorem mvfderiv_comp_apply_apply {Γ : N → F →L[ℝ] F →L[ℝ] F} {w ψ : M → F}
    (hΓ : MDifferentiableAt J 𝓘(ℝ, F →L[ℝ] F →L[ℝ] F) Γ (f x))
    (hf : MDifferentiableAt I J f x) (hw : MDifferentiableAt I 𝓘(ℝ, F) w x)
    (hψ : MDifferentiableAt I 𝓘(ℝ, F) ψ x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ Γ (f y) (w y) (ψ y)) x v =
      mvfderiv J Γ (f x) (mfderiv I J f x v) (w x) (ψ x) + Γ (f x) (mvfderiv I w x v) (ψ x) +
        Γ (f x) (w x) (mvfderiv I ψ x v) := by
  have hΓf : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] F) (fun y ↦ Γ (f y)) x := hΓ.comp x hf
  rw [TauCeti.mvfderiv_clm_apply (hΓf.clm_apply hw) hψ, TauCeti.mvfderiv_clm_apply hΓf hw,
    show (fun y ↦ Γ (f y)) = Γ ∘ f from rfl, mvfderiv_comp_apply x hΓ hf]
  simp only [add_apply]

/-- **The iterated covariant derivative in the chart at `f x`.** For a field `V` along `f` which is
`C²` at `x` and a field `Y` differentiable at `x`, the covariant derivative of `∇_Y V` along `f`
in the direction `v`, read in the chart of `N` at `f x`. -/
private theorem alongMap_alongMap_eq_symmL
    (hV : ContMDiffAt I J.tangent 2 (fun y ↦ TotalSpace.mk' F (f y) (V y)) x)
    {Y : Π y : M, TangentSpace I y}
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x)
    (v : TangentSpace I x) :
    letI e := trivializationAt F (TangentSpace J) (f x)
    letI Γ := christoffelMap (e := e) (finBasis ℝ F) (cov.isCovariantDerivativeOn (s := e.baseSet))
    letI w := sectionCoord ℝ (F := F) f V (f x)
    letI φ := extChartAt J (f x) ∘ f
    cov.alongMap I f (fun y ↦ cov.alongMap I f V y (Y y)) x v =
      e.symmL ℝ (f x) (mvfderiv I (fun y ↦ mvfderiv I w y (Y y)) x v +
        (mvfderiv J Γ (f x) (mfderiv I J f x v) (w x) (mvfderiv I φ x (Y x)) +
          Γ (f x) (mvfderiv I w x v) (mvfderiv I φ x (Y x)) +
          Γ (f x) (w x) (mvfderiv I (fun y ↦ mvfderiv I φ y (Y y)) x v)) +
        Γ (f x) (mvfderiv I w x (Y x) + Γ (f x) (w x) (mvfderiv I φ x (Y x)))
          (mvfderiv I φ x v)) := by
  have : IsManifold J 2 N := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  have : IsManifold J (∞ + 1 + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  have : ContMDiffVectorBundle (∞ + 1) F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  set e := trivializationAt F (TangentSpace J) (f x)
  have he : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  set Γ := christoffelMap (e := e) (finBasis ℝ F) hcov
  set w := sectionCoord ℝ (F := F) f V (f x)
  set φ := extChartAt J (f x) ∘ f
  have hf : ContMDiffAt I J 2 f x :=
    (Bundle.contMDiffAt_proj (IB := J) (F := F) (TangentSpace J)).comp x hV
  have hfd : MDifferentiableAt I J f x := hf.mdifferentiableAt (by norm_num)
  have hw : ContMDiffAt I 𝓘(ℝ, F) 2 w x :=
    ((contMDiffWithinAt_sectionCoord_iff f V (hf.contMDiffWithinAt (s := Set.univ)) he).2
      hV.contMDiffWithinAt).contMDiffAt Filter.univ_mem
  have hwd : MDifferentiableAt I 𝓘(ℝ, F) w x := hw.mdifferentiableAt (by norm_num)
  have hφ : ContMDiffAt I 𝓘(ℝ, F) 2 φ x := (contMDiffAt_extChartAt (n := 2)).comp x hf
  have := cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) e.open_baseSet
  have hΓd : MDifferentiableAt J 𝓘(ℝ, F →L[ℝ] F →L[ℝ] F) Γ (f x) :=
    ((contMDiffOn_christoffelMap (e := e) (n := ∞) (finBasis ℝ F) hcov).contMDiffAt
      (e.open_baseSet.mem_nhds he)).mdifferentiableAt (by simp)
  have h1 := TauCeti.mdifferentiableAt_mvfderiv_apply hw le_rfl hY
  have h2 := TauCeti.mdifferentiableAt_mvfderiv_apply hφ le_rfl hY
  have h3 : MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ Γ (f y) (w y) (mvfderiv I φ y (Y y))) x :=
    (hΓd.comp x hfd).clm_apply hwd |>.clm_apply h2
  -- Near `x`, `∇_Y V` reads as `dw(Y) + Γ(w, dφ(Y))` in the chart.
  have hev := sectionCoord_alongMap_eventuallyEq cov hV Y
  have hU : MDifferentiableAt I J.tangent
      (fun y ↦ TotalSpace.mk' F (f y) (cov.alongMap I f V y (Y y))) x :=
    (mdifferentiableAt_sectionCoord_iff f _ hfd he).1 ((h1.add h3).congr_of_eventuallyEq hev)
  rw [cov.alongMap_apply_of_mem_baseSet hU he, hev.mvfderiv_eq, hev.eq_of_nhds,
    show (fun y ↦ mvfderiv I w y (Y y) + Γ (f y) (w y) (mvfderiv I φ y (Y y))) =
      (fun y ↦ mvfderiv I w y (Y y)) + fun y ↦ Γ (f y) (w y) (mvfderiv I φ y (Y y)) from rfl,
    mvfderiv_add h1 h3, add_apply, mvfderiv_comp_apply_apply hΓd hfd hwd h2]

/-- **Covariant derivatives along a map commute up to curvature.** For a smooth connection `∇` on
the tangent bundle of `N`, a field `V` along `f : M → N` which is `C²` at `x` (as a map into the
tangent bundle) and vector fields `X`, `Y` on `M` differentiable at `x`,
`∇_X ∇_Y V - ∇_Y ∇_X V - ∇_[X, Y] V = R(df X, df Y) V` at `x`. No metric or torsion hypothesis on
`∇` is needed. -/
theorem alongMap_alongMap_sub_alongMap_alongMap [CompleteSpace E]
    (hV : ContMDiffAt I J.tangent 2 (fun y ↦ TotalSpace.mk' F (f y) (V y)) x)
    {X Y : Π y : M, TangentSpace I y}
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x) :
    cov.alongMap I f (fun y ↦ cov.alongMap I f V y (Y y)) x (X x) -
        cov.alongMap I f (fun y ↦ cov.alongMap I f V y (X y)) x (Y x) -
        cov.alongMap I f V x (mlieBracket I X Y x) =
      cov.curvatureTensor (f x) (mfderiv I J f x (X x)) (mfderiv I J f x (Y x)) (V x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  set e := trivializationAt F (TangentSpace J) (f x) with he_def
  have he : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  set b := finBasis ℝ F with hb_def
  have hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  set Γ := christoffelMap (e := e) b hcov with hΓ_def
  set w := sectionCoord ℝ (F := F) f V (f x) with hw_def
  set φ := extChartAt J (f x) ∘ f with hφ_def
  have hf : ContMDiffAt I J 2 f x :=
    (Bundle.contMDiffAt_proj (IB := J) (F := F) (TangentSpace J)).comp x hV
  have hw : ContMDiffAt I 𝓘(ℝ, F) 2 w x :=
    ((contMDiffWithinAt_sectionCoord_iff f V (hf.contMDiffWithinAt (s := Set.univ)) he).2
      hV.contMDiffWithinAt).contMDiffAt Filter.univ_mem
  have hφ : ContMDiffAt I 𝓘(ℝ, F) 2 φ x := (contMDiffAt_extChartAt (n := 2)).comp x hf
  -- At the chart centre the trivialization is the identity and `dφ_x = df_x`.
  have hsymm (v : F) : e.symmL ℝ (f x) v = v := symmL_trivializationAt_self (I := J) (f x) v
  have hsymm' (v : F) : e.symm (f x) v = v := by
    rw [← e.symmL_apply (R := ℝ) he]
    exact hsymm v
  have hd (v : TangentSpace I x) : mvfderiv I φ x v = mfderiv I J f x v := by
    rw [hφ_def, mvfderiv_apply_eq_mfderiv_apply,
      mfderiv_comp x (mdifferentiableAt_extChartAt (mem_chart_source G (f x)))
        (hf.mdifferentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply, TauCeti.mfderiv_extChartAt_eq_id]
    rfl
  have hVx : V x = w x := by
    rw [hw_def, sectionCoord_apply]
    exact (e.symmL_continuousLinearMapAt (R := ℝ) he (V x)).symm.trans (hsymm _)
  -- The chart formula for the curvature tensor at `f x`.
  have hR := curvatureTensor_symm_trivializationAt cov b (f x) (mem_extChartAt_source (f x))
    (mvfderiv I φ x (X x)) (mvfderiv I φ x (Y x)) (w x)
  simp only [← he_def, ← hΓ_def] at hR
  rw [hsymm' (mvfderiv I φ x (X x)), hsymm' (mvfderiv I φ x (Y x)), hsymm' (w x),
    ← e.symmL_apply (R := ℝ) he] at hR
  rw [alongMap_alongMap_eq_symmL cov hV hY, alongMap_alongMap_eq_symmL cov hV hX,
    cov.alongMap_apply_of_mem_baseSet (hV.mdifferentiableAt (by norm_num)) he, hVx]
  simp only [← he_def, ← hb_def, ← hΓ_def, ← hw_def, ← hφ_def]
  -- Second derivatives of `w` and `φ` give the bracket term.
  rw [mvfderiv_mlieBracket hw (by simp) hX hY, mvfderiv_mlieBracket hφ (by simp) hX hY,
    ← map_sub, ← map_sub, ← hd, ← hd, hR]
  have hadd (a a' : F) (c : TangentSpace J (f x)) :
      Γ (f x) (a + a') c = Γ (f x) a c + Γ (f x) a' c := by
    rw [map_add]
    rfl
  congr 1
  simp only [map_sub, hd]
  rw [hadd, hadd]
  abel

end CovariantDerivative
