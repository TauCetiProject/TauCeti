/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.FamilyVariation
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv

/-!
# The derivative of a map on a vector bundle along the fibres

Let `V → M` be a real vector bundle and let `Φ` be a map from the total space of `V` to a product
`M × N`. For `w` in the total space, the derivative of the second component `(Φ ·).2` along the
fibre through `w` is a linear map `L_w` from the fibre `V_{π w}` to the tangent space of `N` at
`(Φ w).2`. When `Φ` is the exponential chart along a map `f₀ : M → N`, `L_w` is the derivative of
the exponential map of `N` at `w`, restricted to the fibre.

This file defines `L_w` and shows that, for `Φ` smooth, it sends smooth fields `b w ∈ V_{π w}` to
smooth vector fields along `(Φ ·).2`. It uses no connection on `V`.

## Main definitions

* `TauCeti.Manifold.fiberwiseDeriv`: the derivative `L_w` along the fibre.

## Main results

* `TauCeti.Manifold.fiberwiseDeriv_apply`: `L_w b` is the second component of the image under
  `dΦ_w` of the velocity of the line `r ↦ w + r • b` in the fibre.
* `TauCeti.Manifold.mfderiv_snd_totalSpaceMk_add_smul_apply_one`,
  `TauCeti.Manifold.mk_fiberwiseDeriv_eq`: `L_w b` is the velocity at `0` of the curve
  `r ↦ (Φ (w + r • b)).2`, as an equality in the model space of `N` and in the tangent bundle.
* `TauCeti.Manifold.curveVelocity_snd_smul_eq_fiberwiseDeriv`: at a zero vector, `L_w b` is the
  velocity at `0` of the curve `t ↦ (Φ (π w, t • b)).2`.
* `TauCeti.Manifold.contMDiffAt_snd_totalSpaceMk_smul`: for a `C^n` section `ξ`, the family of maps
  `(t, y) ↦ (Φ (y, t • ξ y)).2` is jointly `C^n`.
* `TauCeti.Manifold.contMDiffAt_fiberwiseDeriv_apply`: `L_w` sends smooth fields to smooth fields.
* `TauCeti.Manifold.bijective_fiberwiseDeriv`: `L_w` is bijective when `Φ` is a partial
  diffeomorphism over the identity of `M` and `w` lies in its source.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

namespace TauCeti.Manifold

variable (I I')

/-- The derivative at `w` of the second component of `Φ : V → M × N` along the fibre through `w`,
as a linear map from that fibre to the tangent space of `N`. -/
def fiberwiseDeriv (Φ : TotalSpace F V → M × N) (w : TotalSpace F V) :
    V w.proj →L[ℝ] TangentSpace I' (Φ w).2 :=
  (ContinuousLinearMap.snd ℝ E E') ∘L
    (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w : E × F →L[ℝ] E × E') ∘L
      (ContinuousLinearMap.inr ℝ E F) ∘L
        (trivializationAt F V w.proj).continuousLinearMapAt ℝ w.proj

variable {I I'}

/-- The fibre derivative of `Φ` in the direction `b` is the second component of the image under `dΦ`
of the velocity of the line `r ↦ w + r • b` in the fibre. -/
theorem fiberwiseDeriv_apply (Φ : TotalSpace F V → M × N) (w : TotalSpace F V) (b : V w.proj) :
    fiberwiseDeriv I I' Φ w b =
      (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w
        (mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
          (fun r : ℝ ↦ TotalSpace.mk' F w.proj (w.snd + r • b)) 0 (1 : ℝ)) : E × E').2 := by
  rw [mfderiv_totalSpaceMk_add_smul_apply_one]
  -- Tangent spaces of products are the model products `E × F` and `E × E'` by definition, so both
  -- sides are the second component of `dΦ_w (0, b)`, for `b` read in the trivialization.
  rfl

/-- The fibre derivative of `Φ` at `w` in the direction `b` is the velocity at `0` of the curve
`r ↦ (Φ (w + r • b)).2`. The two sides lie in the tangent spaces of `N` at `(Φ (w + 0 • b)).2` and
at `(Φ w).2`, which are both the model space `E'`. -/
theorem mfderiv_snd_totalSpaceMk_add_smul_apply_one {Φ : TotalSpace F V → M × N}
    {w : TotalSpace F V} (hΦ : MDifferentiableAt (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w)
    (b : V w.proj) :
    (mfderiv 𝓘(ℝ) I' (fun r : ℝ ↦ (Φ (TotalSpace.mk' F w.proj (w.snd + r • b))).2) 0 (1 : ℝ) : E') =
      (fiberwiseDeriv I I' Φ w b : E') := by
  have h0 : TotalSpace.mk' F w.proj (w.snd + (0 : ℝ) • b) = w := by simp
  have hd := mfderiv_comp_apply_of_eq (x := (0 : ℝ)) (g := fun z ↦ (Φ z).2)
    (mdifferentiableAt_snd.comp w hΦ) (hasMFDerivAt_totalSpaceMk_add_smul (IB := I) (F := F)
      w.proj w.snd b).mdifferentiableAt h0 (1 : ℝ)
  exact hd.trans ((hΦ.mfderiv_snd_apply _).trans (fiberwiseDeriv_apply Φ w b).symm)

/-- The fibre derivative of `Φ` at the zero vector over `y`, in the direction `b`, is the velocity
at `0` of the curve `t ↦ (Φ (y, t • b)).2`. The two sides lie in the tangent spaces of `N` at
`(Φ (y, 0 • b)).2` and at `(Φ (y, 0)).2`, which are both the model space `E'`. -/
theorem curveVelocity_snd_smul_eq_fiberwiseDeriv {Φ : TotalSpace F V → M × N} {y : M}
    (hΦ : MDifferentiableAt (I.prod 𝓘(ℝ, F)) (I.prod I') Φ (TotalSpace.mk' F y 0)) (b : V y) :
    (curveVelocity I' (fun t : ℝ ↦ (Φ (TotalSpace.mk' F y (t • b))).2) 0 : E') =
      (fiberwiseDeriv I I' Φ (TotalSpace.mk' F y 0) b : E') := by
  have hfun : (fun t : ℝ ↦ (Φ (TotalSpace.mk' F y (t • b))).2) =
      fun t : ℝ ↦ (Φ (TotalSpace.mk' F y (0 + t • b))).2 := by simp only [zero_add]
  rw [curveVelocity_apply]
  -- The tangent spaces of `N` at all points are `E'` by definition.
  exact (congrArg (fun g : ℝ → N ↦ (mfderiv 𝓘(ℝ) I' g 0 (1 : ℝ) : E')) hfun).trans
    (mfderiv_snd_totalSpaceMk_add_smul_apply_one hΦ b)

/-- The fibre derivative as the velocity at `0` of the curve `r ↦ (Φ (w + r • b)).2`. The base
points of the two tangent vectors are equal, but not by definition, so this is an equality in the
tangent bundle. The equality in the model space is `mfderiv_snd_totalSpaceMk_add_smul_apply_one`. -/
theorem mk_fiberwiseDeriv_eq {Φ : TotalSpace F V → M × N} {w : TotalSpace F V}
    (hΦ : MDifferentiableAt (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w) (b : V w.proj) :
    (⟨(Φ w).2, fiberwiseDeriv I I' Φ w b⟩ : TangentBundle I' N) =
      ⟨(Φ (TotalSpace.mk' F w.proj (w.snd + (0 : ℝ) • b))).2,
        mfderiv 𝓘(ℝ) I' (fun r : ℝ ↦ (Φ (TotalSpace.mk' F w.proj (w.snd + r • b))).2) 0
          (1 : ℝ)⟩ :=
  Bundle.TotalSpace.ext (congrArg (fun z ↦ (Φ z).2) (by simp))
    (heq_of_eq (mfderiv_snd_totalSpaceMk_add_smul_apply_one hΦ b).symm)

/-- For a section `ξ` which is `C^n` at `x` and a map `Φ` which is `C^n` at `(x, t₀ • ξ x)`, the
family of maps `(t, y) ↦ (Φ (y, t • ξ y)).2` is jointly `C^n` at `(t₀, x)`. -/
theorem contMDiffAt_snd_totalSpaceMk_smul {n : ℕ∞ω} {Φ : TotalSpace F V → M × N} {ξ : ∀ y, V y}
    {t₀ : ℝ} {x : M}
    (hΦ : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod I') n Φ (TotalSpace.mk' F x (t₀ • ξ x)))
    (hξ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (ξ y)) x) :
    ContMDiffAt (𝓘(ℝ).prod I) I' n
      (Function.uncurry fun (t : ℝ) y ↦ (Φ (TotalSpace.mk' F y (t • ξ y))).2) (t₀, x) :=
  contMDiffAt_snd.comp (t₀, x) (hΦ.comp (t₀, x)
    (contMDiffAt_fst.smul_totalSpace (hξ.comp (t₀, x) contMDiffAt_snd)))

/-- If `Φ` is a partial diffeomorphism from the total space of `V` to `M × N` over the identity of
`M`, then its derivative along the fibre through a point of its source is bijective. -/
theorem bijective_fiberwiseDeriv {n : ℕ∞ω}
    {Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, F)) (I.prod I') (TotalSpace F V) (M × N) n} (hn : n ≠ 0)
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {w : TotalSpace F V} (hw : w ∈ Φ.source) :
    Function.Bijective (fiberwiseDeriv I I' Φ w) := by
  have hbase := FiberBundle.mem_baseSet_trivializationAt F V w.proj
  have hinv := (Φ.isInvertible_mfderiv hn hw).bijective
  have hfst (ζ : E × F) : (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w ζ : E × E').1 = ζ.1 :=
    fst_mfderiv_apply_of_proj_eq (Φ.mdifferentiableAt hn hw)
      (eventually_of_mem (Φ.open_source.mem_nhds hw) hproj) ζ
  -- By definition `L_w b` is the second component of `dΦ_w (0, b)`, for `b` read in the
  -- trivialization; the tangent spaces are the model spaces `E × F` and `E × E'` by definition.
  have hL (b : V w.proj) : (fiberwiseDeriv I I' Φ w b : E') =
      (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w
        (((0 : E), (trivializationAt F V w.proj).continuousLinearMapAt ℝ w.proj b) : E × F) :
          E × E').2 := rfl
  constructor
  · refine (injective_iff_map_eq_zero (fiberwiseDeriv I I' Φ w)).2 fun b hb ↦ ?_
    have h0 := hinv.injective ((Prod.ext (hfst _) ((hL b).symm.trans hb) :
      (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w
        (((0 : E), (trivializationAt F V w.proj).continuousLinearMapAt ℝ w.proj b) : E × F) :
          E × E') = 0).trans (map_zero (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w)).symm)
    rw [← (trivializationAt F V w.proj).symmL_continuousLinearMapAt (R := ℝ) hbase b,
      show (trivializationAt F V w.proj).continuousLinearMapAt ℝ w.proj b = 0 from
        congrArg Prod.snd h0, map_zero]
  · intro c
    obtain ⟨ζ, hζ⟩ := hinv.surjective ((0, c) : E × E')
    refine ⟨(trivializationAt F V w.proj).symmL ℝ w.proj (ζ : E × F).2, (hL _).trans ?_⟩
    rw [(trivializationAt F V w.proj).continuousLinearMapAt_symmL hbase]
    have hζ' : (((0 : E), (ζ : E × F).2) : E × F) = ζ :=
      Prod.ext ((congrArg Prod.fst hζ).symm.trans (hfst ζ)) rfl
    exact (congrArg (fun z : E × F ↦ (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod I') Φ w z : E × E').2)
      hζ').trans (congrArg Prod.snd hζ)

section Smooth

variable [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I] [IsManifold I' ∞ N]

/-- The fibre derivative of a map `Φ : V → M × N` which is smooth at `w₀` sends a field
`b w ∈ V_{π w}` which is smooth in `w` to a smooth vector field along `(Φ ·).2`. -/
theorem contMDiffAt_fiberwiseDeriv_apply {Φ : TotalSpace F V → M × N}
    {w₀ : TotalSpace F V} (hΦ : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod I') ∞ Φ w₀)
    {b : Π w : TotalSpace F V, V w.proj}
    (hb : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun w ↦ TotalSpace.mk' F w.proj (b w)) w₀) :
    ContMDiffAt (I.prod 𝓘(ℝ, F)) I'.tangent ∞ (fun w : TotalSpace F V ↦
      (⟨(Φ w).2, fiberwiseDeriv I I' Φ w (b w)⟩ : TangentBundle I' N)) w₀ := by
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  have : IsManifold (I.prod 𝓘(ℝ, F)) 1 (TotalSpace F V) :=
    Bundle.TotalSpace.isManifold (IB := I) F V
  -- The translates `w + r • b w`, jointly smooth in `r` and `w`.
  have hc : ContMDiffAt (𝓘(ℝ).prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) ∞
      (fun q : ℝ × TotalSpace F V ↦ TotalSpace.mk' F q.2.proj (q.2.snd + q.1 • b q.2))
      (0, w₀) := by
    have hid : ContMDiffAt (𝓘(ℝ).prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : ℝ × TotalSpace F V ↦ TotalSpace.mk' F (E := V) q.2.proj q.2.snd) (0, w₀) :=
      contMDiffAt_snd
    exact hid.add_sectionAlong
      (contMDiffAt_fst.smul_totalSpace (hb.comp ((0 : ℝ), w₀) contMDiffAt_snd))
  -- The fibre derivative is the variation field at `0` of their images under `(Φ ·).2`.
  let f (r : ℝ) (w : TotalSpace F V) : N := (Φ (TotalSpace.mk' F w.proj (w.snd + r • b w))).2
  have hf : ContMDiffAt (𝓘(ℝ).prod (I.prod 𝓘(ℝ, F))) I' ∞ (Function.uncurry f) (0, w₀) :=
    contMDiffAt_snd.comp ((0 : ℝ), w₀) (ContMDiffAt.comp_of_eq hΦ hc (by simp))
  -- `Φ` is differentiable near `w₀`, where the variation field is the fibre derivative.
  have : IsManifold (I.prod I') 1 (M × N) := .of_le (n := ∞) (by simp)
  have hΦ₁ := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hΦ.of_le (by simp))
  refine (TauCeti.contMDiffAt_familyVariationField (m := ∞) hf (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [hΦ₁] with w hw
  rw [TauCeti.familyVariationField_apply, curveVelocity_apply]
  exact mk_fiberwiseDeriv_eq (hw.mdifferentiableAt (by simp)) (b w)

end Smooth

end TauCeti.Manifold
