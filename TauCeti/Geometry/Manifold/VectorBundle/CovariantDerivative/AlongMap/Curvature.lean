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

Let `f : M → N` be a map and `∇` a smooth covariant derivative on a vector bundle `B` over `N`.
For a section `V` of `B` along `f` and vector fields `X`, `Y` on `M`, `∇_Y V : y ↦ ∇_{Y y} V` is
again a section along `f` (`CovariantDerivative.alongMap`). The commutator of two such derivatives
is the curvature of `∇` evaluated on the images of `X` and `Y`:

`∇_X ∇_Y V - ∇_Y ∇_X V - ∇_[X, Y] V = R(df X, df Y) V`.

No metric or torsion hypothesis is needed, and `f` need not be an immersion. On the pullback
bundle `f *ᵖ B`, covariant differentiation along `f` is the pullback connection, so this identity
says that the curvature of the pullback connection is the pulled-back curvature
(`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback.Curvature`). On the
tangent bundle of `N` it is the identity behind the Gauss, Codazzi and Ricci equations of an
immersion, and it specializes to the parametrized-surface identity
`CovariantDerivative.alongCurve_alongCurve_sub_alongCurve_alongCurve`.

The proof reads everything in the preferred trivialization `e` of `B` at `f x` and the chart of
`N` at `f x`. With `w` and `φ` the readings of `V` and of `f`, and `Γ` the bundle Christoffel map
of `e` and of the chart, `∇_Y V` reads as `dw(Y) + Γ(w, dφ(Y))` near `x`
(`CovariantDerivative.sectionCoord_alongMap_eventuallyEq`). Differentiating once more along `X`
and antisymmetrizing, the second derivatives of `w` and `φ` give the bracket term
(`mvfderiv_mlieBracket`), the mixed terms `Γ(dw(X), dφ(Y))` cancel, and the remaining terms are the
coordinate formula for the curvature tensor
(`CovariantDerivative.curvatureTensor_symm_trivializationAt_bundle`).

## Main results

* `CovariantDerivative.alongMap_alongMap_sub_alongMap_alongMap`: the commutator of covariant
  derivatives along a map is the pulled-back curvature.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 7 (the curvature convention `R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §11 (curvature of induced and pulled-back connections).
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
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  {B : N → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ y, AddCommGroup (B y)] [∀ y, Module ℝ (B y)] [∀ y, TopologicalSpace (B y)]
  [∀ y, IsTopologicalAddGroup (B y)] [∀ y, ContinuousSMul ℝ (B y)]
  [FiberBundle F₀ B] [VectorBundle ℝ F₀ B] [ContMDiffVectorBundle ∞ F₀ B J]
  (cov : _root_.CovariantDerivative J F₀ B) [ContMDiffCovariantDerivative cov ∞]
  {f : M → N} {V : Π y : M, B (f y)} {x : M}

/-- **The iterated covariant derivative in coordinates at `f x`.** For a section `V` of `B` along
`f` which is `C²` at `x` and a field `Y` differentiable at `x`, the covariant derivative of
`∇_Y V` along `f` in the direction `v`, read in the preferred trivialization of `B` and the chart
of `N` at `f x`. -/
private theorem alongMap_alongMap_eq_symmL
    (hV : ContMDiffAt I (J.prod 𝓘(ℝ, F₀)) 2 (fun y ↦ TotalSpace.mk' F₀ (f y) (V y)) x)
    {Y : Π y : M, TangentSpace I y}
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x)
    (v : TangentSpace I x) :
    letI e := trivializationAt F₀ B (f x)
    letI Γ := bundleChristoffelMap (e := e) (finBasis ℝ F₀)
      (trivializationAt F (TangentSpace J) (f x)) (cov.isCovariantDerivativeOn (s := e.baseSet))
    letI w := sectionCoord ℝ (F := F₀) f V (f x)
    letI φ := extChartAt J (f x) ∘ f
    cov.alongMap I f (fun y ↦ cov.alongMap I f V y (Y y)) x v =
      e.symmL ℝ (f x) (mvfderiv I (fun y ↦ mvfderiv I w y (Y y)) x v +
        (mvfderiv J Γ (f x) (mfderiv I J f x v) (w x) (mvfderiv I φ x (Y x)) +
          Γ (f x) (mvfderiv I w x v) (mvfderiv I φ x (Y x)) +
          Γ (f x) (w x) (mvfderiv I (fun y ↦ mvfderiv I φ y (Y y)) x v)) +
        Γ (f x) (mvfderiv I w x (Y x) + Γ (f x) (w x) (mvfderiv I φ x (Y x)))
          (mvfderiv I φ x v)) := by
  have : ContMDiffVectorBundle 2 F₀ B J := .of_le (n := ∞) (by simp)
  set e := trivializationAt F₀ B (f x)
  set eT := trivializationAt F (TangentSpace J) (f x)
  have he : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F₀ B (f x)
  have heT : f x ∈ eT.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  set Γ := bundleChristoffelMap (e := e) (finBasis ℝ F₀) eT hcov
  set w := sectionCoord ℝ (F := F₀) f V (f x)
  set φ := extChartAt J (f x) ∘ f
  have hf : ContMDiffAt I J 2 f x := (Bundle.contMDiffAt_proj (IB := J) (F := F₀) B).comp x hV
  have hfd : MDifferentiableAt I J f x := hf.mdifferentiableAt (by norm_num)
  have hw : ContMDiffAt I 𝓘(ℝ, F₀) 2 w x := contMDiffAt_sectionCoord f V hV he
  have hwd : MDifferentiableAt I 𝓘(ℝ, F₀) w x := hw.mdifferentiableAt (by norm_num)
  have hφ : ContMDiffAt I 𝓘(ℝ, F) 2 φ x := (contMDiffAt_extChartAt (n := 2)).comp x hf
  have : ContMDiffVectorBundle (∞ + 1) F₀ B J := by
    simpa using (inferInstance : ContMDiffVectorBundle ∞ F₀ B J)
  have hΓd : MDifferentiableAt J 𝓘(ℝ, F₀ →L[ℝ] F →L[ℝ] F₀) Γ (f x) :=
    ((cov.contMDiffOn_bundleChristoffelMap (n := ∞) (finBasis ℝ F₀) e eT).contMDiffAt
      ((e.open_baseSet.inter eT.open_baseSet).mem_nhds ⟨he, heT⟩)).mdifferentiableAt (by simp)
  have h1 := TauCeti.mdifferentiableAt_mvfderiv_apply hw le_rfl hY
  have h2 := TauCeti.mdifferentiableAt_mvfderiv_apply hφ le_rfl hY
  have h3 : MDifferentiableAt I 𝓘(ℝ, F₀) (fun y ↦ Γ (f y) (w y) (mvfderiv I φ y (Y y))) x :=
    (hΓd.comp x hfd).clm_apply hwd |>.clm_apply h2
  -- Near `x`, `∇_Y V` reads as `dw(Y) + Γ(w, dφ(Y))` in the trivialization.
  have hev := cov.sectionCoord_alongMap_eventuallyEq (hV.of_le (by norm_num)) Y
  have hU := cov.mdifferentiableAt_alongMap_apply (n := ∞) (by simp) hV hY
  rw [cov.alongMap_apply_of_mem_baseSet hU he heT, hev.mvfderiv_eq, hev.eq_of_nhds,
    ← Pi.add_def, mvfderiv_add h1 h3, add_apply,
    TauCeti.mvfderiv_comp_clm_apply_apply hΓd hfd hwd h2]

/-- **Covariant derivatives along a map commute up to curvature.** For a smooth connection `∇` on
a vector bundle `B` over `N`, a section `V` of `B` along `f : M → N` which is `C²` at `x` (as a map
into the total space) and vector fields `X`, `Y` on `M` differentiable at `x`,
`∇_X ∇_Y V - ∇_Y ∇_X V - ∇_[X, Y] V = R(df X, df Y) V` at `x`. No metric or torsion hypothesis on
`∇` is needed. -/
theorem alongMap_alongMap_sub_alongMap_alongMap [CompleteSpace E]
    (hV : ContMDiffAt I (J.prod 𝓘(ℝ, F₀)) 2 (fun y ↦ TotalSpace.mk' F₀ (f y) (V y)) x)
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
  have : ContMDiffVectorBundle 2 F₀ B J := .of_le (n := ∞) (by simp)
  set e := trivializationAt F₀ B (f x) with he_def
  set eT := trivializationAt F (TangentSpace J) (f x) with heT_def
  have he : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F₀ B (f x)
  have heT : f x ∈ eT.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  set b := finBasis ℝ F₀ with hb_def
  have hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  set Γ := bundleChristoffelMap (e := e) b eT hcov with hΓ_def
  set w := sectionCoord ℝ (F := F₀) f V (f x) with hw_def
  set φ := extChartAt J (f x) ∘ f with hφ_def
  have hf : ContMDiffAt I J 2 f x := (Bundle.contMDiffAt_proj (IB := J) (F := F₀) B).comp x hV
  have hw : ContMDiffAt I 𝓘(ℝ, F₀) 2 w x := contMDiffAt_sectionCoord f V hV he
  have hφ : ContMDiffAt I 𝓘(ℝ, F) 2 φ x := (contMDiffAt_extChartAt (n := 2)).comp x hf
  -- At the chart centre the tangent trivialization is the identity and `dφ_x = df_x`.
  have hsymm (u : F) : eT.symm (f x) u = u := by
    rw [← eT.symmL_apply (R := ℝ) heT]
    exact symmL_trivializationAt_self (I := J) (f x) u
  have hd (v : TangentSpace I x) : mvfderiv I φ x v = mfderiv I J f x v :=
    TauCeti.mvfderiv_extChartAt_comp_apply_self hf.continuousAt v
  -- `V x` has coordinates `w x` in `e`.
  have hVx : e.symm (f x) (w x) = V x := by
    rw [hw_def, sectionCoord_apply, ← e.symmL_apply (R := ℝ) he]
    exact e.symmL_continuousLinearMapAt (R := ℝ) he (V x)
  -- The coordinate formula for the curvature tensor at `f x`.
  have hR := curvatureTensor_symm_trivializationAt_bundle cov b (f x) he
    (mem_extChartAt_source (f x)) (mvfderiv I φ x (X x)) (mvfderiv I φ x (Y x)) (w x)
  simp only [← he_def, ← heT_def, ← hΓ_def] at hR
  rw [hsymm (mvfderiv I φ x (X x)), hsymm (mvfderiv I φ x (Y x)), hVx,
    ← e.symmL_apply (R := ℝ) he] at hR
  rw [alongMap_alongMap_eq_symmL cov hV hY, alongMap_alongMap_eq_symmL cov hV hX,
    cov.alongMap_apply_of_mem_baseSet (hV.mdifferentiableAt (by norm_num)) he heT]
  simp only [← he_def, ← heT_def, ← hb_def, ← hΓ_def, ← hw_def, ← hφ_def]
  -- Second derivatives of `w` and `φ` give the bracket term.
  rw [mvfderiv_mlieBracket hw (by simp) hX hY, mvfderiv_mlieBracket hφ (by simp) hX hY,
    ← map_sub, ← map_sub, ← hd, ← hd, hR]
  have hadd (a a' : F₀) (c : TangentSpace J (f x)) :
      Γ (f x) (a + a') c = Γ (f x) a c + Γ (f x) a' c := by
    rw [map_add]
    -- `c : TangentSpace J (f x)` is applied to maps on `F`, which is the same type by definition;
    -- `add_apply` does not match through this unfolding (nor with `c : F` at the uses), so `rfl`
    -- closes it.
    rfl
  congr 1
  simp only [map_sub, hd]
  rw [hadd, hadd]
  abel

end CovariantDerivative
