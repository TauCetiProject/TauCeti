/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.Wave.Operator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.Calculus.TangentCone.LevelSet

/-!
# Wave maps

A wave map on `I × E` into a set `N ⊆ ℝᵐ` is a smooth map `u : I × E → N` whose wave operator
`Pu = ∂ₜ²u - Δu` is orthogonal to the tangent cone of `N` at every point. This file defines wave
maps and writes the equation for a hypersurface `N = {g = 0}` explicitly.

## Main definitions

* `TauCeti.IsWaveMapOn N I u`: `u` is a wave map on `I × E` into `N`.

## Main statements

* `TauCeti.fderiv_apply_waveOp_of_comp_eq_zero`: if `g ∘ u = 0`, then
  `Dg(u)(Pu) = -(D²g(u)(∂ₜu, ∂ₜu) - Σᵢ D²g(u)(∂ᵢu, ∂ᵢu))`.
* `TauCeti.isWaveMapOn_setOf_eq_zero_iff`: for `N = {g = 0}` with `∇g ≠ 0` on `N`, a smooth map
  into `N` is a wave map exactly when
  `Pu = -|∇g(u)|⁻² (D²g(u)(∂ₜu, ∂ₜu) - Σᵢ D²g(u)(∂ᵢu, ∂ᵢu)) ∇g(u)`.

## Implementation notes

The tangent cone of the level set `{g = 0}` at a regular point is the hyperplane `∇g(u)ᗮ`, by
`HasStrictFDerivAt.tangentConeAt_preimage_singleton`. Differentiating `g(u) = 0` twice in time
and along an orthonormal basis of `E` gives the formula for `Dg(u)(Pu)`, and a vector orthogonal to
`∇g(u)ᗮ` is a multiple of `∇g(u)`.

## References

* D. Tataru, *The wave maps equation*, Bull. Amer. Math. Soc. 41 (2004), 185–204, (3), p. 186.
* J. Shatah, M. Struwe, *Geometric Wave Equations*, Courant Lecture Notes 2 (1998), p. 4.
-/

public section

noncomputable section

open Filter Topology Set InnerProductSpace
open scoped RealInnerProductSpace ContDiff Laplacian Gradient

namespace TauCeti

section SecondDeriv

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- If `g ∘ f` is constant near `x`, with `f` and `g` of class `C²`, then differentiating twice in
the direction `v` gives `Dg(f x)(D²f(x)(v, v)) = -D²g(f x)(Df(x)v, Df(x)v)`. -/
private theorem fderiv_apply_fderiv_fderiv_of_comp_eq {g : F → G} {f : E → F} {x : E}
    (hg : ContDiffAt ℝ 2 g (f x)) (hf : ContDiffAt ℝ 2 f x)
    (h : ∀ᶠ y in 𝓝 x, g (f y) = g (f x)) (v : E) :
    fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x v v) =
      -fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x v) (fderiv ℝ f x v) := by
  -- the first derivative `y ↦ Dg(f y)(Df(y) v)` of `g ∘ f` in the direction `v` vanishes near `x`
  have h0 : ∀ᶠ y in 𝓝 x, fderiv ℝ g (f y) (fderiv ℝ f y v) = 0 := by
    filter_upwards [hf.eventually (by simp), hf.continuousAt.tendsto.eventually
      (hg.eventually (by simp)), h.eventually_nhds] with y hfy hgy hy
    have e := (hgy.differentiableAt (by simp)).hasFDerivAt.comp y
      (hfy.differentiableAt (by simp)).hasFDerivAt
    have := congrArg (· v) (e.unique ((hasFDerivAt_const (g (f x)) y).congr_of_eventuallyEq hy))
    simpa using this
  have hDg : DifferentiableAt ℝ (fderiv ℝ g) (f x) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e := (hDg.hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt).clm_apply
    ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x hDf.hasFDerivAt)
  have := congrArg (· v) (e.unique ((hasFDerivAt_const (0 : G) x).congr_of_eventuallyEq h0))
  rw [eq_neg_iff_add_eq_zero]
  simpa using this

end SecondDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ}

/-- A wave map on `I × E` into `N ⊆ ℝᵐ`: `u` is smooth on `I × E`, takes values in `N`, and
`Pu(t, x)` is orthogonal to the tangent cone of `N` at `u(t, x)`. Time derivatives are two-sided,
so `I` should be open. -/
def IsWaveMapOn (N : Set (EuclideanSpace ℝ (Fin m))) (I : Set ℝ)
    (u : ℝ → E → EuclideanSpace ℝ (Fin m)) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry u) (I ×ˢ univ) ∧ ∀ t ∈ I, ∀ x, u t x ∈ N ∧
    ∀ v ∈ tangentConeAt ℝ N (u t x), ⟪waveOp u t x, v⟫_ℝ = 0

/-- If `g ∘ u = 0` on `I × E` for a `C²` function `g`, then
`Dg(u)(Pu) = -(D²g(u)(∂ₜu, ∂ₜu) - Σᵢ D²g(u)(∂ᵢu, ∂ᵢu))`. -/
theorem fderiv_apply_waveOp_of_comp_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : F → ℝ} (hg : ContDiff ℝ 2 g) {I : Set ℝ} (hI : IsOpen I)
    {u : ℝ → E → F} (hu : ContDiffOn ℝ 2 (Function.uncurry u) (I ×ˢ univ))
    (h0 : ∀ t ∈ I, ∀ x, g (u t x) = 0) {t : ℝ} (ht : t ∈ I) (x : E) :
    fderiv ℝ g (u t x) (waveOp u t x) =
      -(fderiv ℝ (fderiv ℝ g) (u t x) (timeDeriv u t x) (timeDeriv u t x) -
        ∑ i, fderiv ℝ (fderiv ℝ g) (u t x) (fderiv ℝ (u t) x (stdOrthonormalBasis ℝ E i))
          (fderiv ℝ (u t) x (stdOrthonormalBasis ℝ E i))) := by
  have hC : ContDiffAt ℝ 2 (Function.uncurry u) (t, x) :=
    hu.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
  -- the time section
  have hγ : ContDiffAt ℝ 2 (fun s ↦ u s x) t :=
    hC.comp t (contDiffAt_id.prodMk contDiffAt_const)
  have hγd : DifferentiableAt ℝ (fderiv ℝ fun s ↦ u s x) t :=
    (hγ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have htime : deriv (deriv fun s ↦ u s x) t = fderiv ℝ (fderiv ℝ fun s ↦ u s x) t 1 1 :=
    (((ContinuousLinearMap.apply ℝ F (1 : ℝ)).hasFDerivAt.comp t
      hγd.hasFDerivAt).hasDerivAt).deriv
  have hT := fderiv_apply_fderiv_fderiv_of_comp_eq hg.contDiffAt hγ
    (eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ by simp only [h0 s hs x, h0 t ht x]) 1
  -- the space section
  have hf : ContDiffAt ℝ 2 (u t) x := hC.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hS (v : E) := fderiv_apply_fderiv_fderiv_of_comp_eq hg.contDiffAt hf
    (Eventually.of_forall fun y ↦ by simp only [h0 t ht y, h0 t ht x]) v
  rw [waveOp_def, map_sub, htime, hT, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, map_sum]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hS,
    timeDeriv_def, Finset.sum_neg_distrib]
  rw [deriv]
  ring

/-- If `n ≠ 0`, a vector `P` is orthogonal to every `v ⊥ n` exactly when
`P = (⟪P, n⟫ / ‖n‖²) n`. -/
private theorem forall_inner_eq_zero_iff_eq_smul {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {n P : F} (hn : n ≠ 0) :
    (∀ v, ⟪n, v⟫ = 0 → ⟪P, v⟫ = 0) ↔ P = (⟪P, n⟫ / ‖n‖ ^ 2) • n := by
  refine ⟨fun h ↦ ?_, fun h v hv ↦ by rw [h, real_inner_smul_left, real_inner_comm, hv, mul_zero]⟩
  -- the component `w` of `P` orthogonal to `n` is orthogonal to `P`, hence zero
  set w := P - (⟪P, n⟫ / ‖n‖ ^ 2) • n
  have hw : ⟪n, w⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm,
      div_mul_cancel₀ _ (by positivity), sub_self]
  have : ⟪w, w⟫ = 0 := by
    rw [inner_sub_left, h w hw, real_inner_smul_left, hw, mul_zero, sub_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

/-- **Wave maps into a hypersurface.** Let `N = {g = 0}` with `g` of class `C²` and `∇g ≠ 0` on
`N`. A smooth map `u` into `N` is a wave map exactly when
`Pu = -|∇g(u)|⁻² (∇²g(u)(∂ₜu, ∂ₜu) - Σᵢ ∇²g(u)(∂ᵢu, ∂ᵢu)) ∇g(u)`. -/
theorem isWaveMapOn_setOf_eq_zero_iff {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiff ℝ 2 g)
    (hg0 : ∀ z, g z = 0 → ∇ g z ≠ 0) {I : Set ℝ} (hI : IsOpen I)
    {u : ℝ → E → EuclideanSpace ℝ (Fin m)} (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (I ×ˢ univ))
    (h0 : ∀ t ∈ I, ∀ x, g (u t x) = 0) :
    IsWaveMapOn {z | g z = 0} I u ↔ ∀ t ∈ I, ∀ x, waveOp u t x =
      -((‖∇ g (u t x)‖ ^ 2)⁻¹ *
        (fderiv ℝ (fderiv ℝ g) (u t x) (timeDeriv u t x) (timeDeriv u t x) -
          ∑ i, fderiv ℝ (fderiv ℝ g) (u t x) (fderiv ℝ (u t) x (stdOrthonormalBasis ℝ E i))
            (fderiv ℝ (u t) x (stdOrthonormalBasis ℝ E i)))) • ∇ g (u t x) := by
  -- the tangent cone of `N` at `u t x` is the hyperplane `∇g(u)ᗮ`
  have hcone (t : ℝ) (ht : t ∈ I) (x : E) :
      tangentConeAt ℝ {z | g z = 0} (u t x) = {v | ⟪∇ g (u t x), v⟫ = 0} := by
    have hd := (hg.contDiffAt : ContDiffAt ℝ 2 g (u t x)).hasStrictFDerivAt_fderiv (by norm_num)
    have hne : fderiv ℝ g (u t x) ≠ 0 := fun h ↦ hg0 _ (h0 t ht x) (by
      rw [gradient, h, map_zero])
    have := hd.tangentConeAt_preimage_singleton
      (Module.Dual.range_eq_top_of_ne_zero (ContinuousLinearMap.coe_injective.ne hne))
      (ContinuousLinearMap.ker_closedComplemented_of_finiteDimensional_range _)
    rw [h0 t ht x] at this
    ext v
    simp only [inner_gradient_left]
    exact Set.ext_iff.1 this v
  have hP (t : ℝ) (ht : t ∈ I) (x : E) := fderiv_apply_waveOp_of_comp_eq_zero hg hI
    (hu.of_le (by norm_num)) h0 ht x
  refine ⟨fun h t ht x ↦ ?_, fun h ↦ ⟨hu, fun t ht x ↦ ⟨h0 t ht x, fun v hv ↦ ?_⟩⟩⟩
  · have := (forall_inner_eq_zero_iff_eq_smul (P := waveOp u t x) (hg0 _ (h0 t ht x))).1
      fun v hv ↦ (h.2 t ht x).2 v (by rw [hcone t ht x]; exact hv)
    rw [this, real_inner_comm, inner_gradient_left, hP t ht x, div_eq_inv_mul, neg_mul_eq_mul_neg]
  · rw [hcone t ht x] at hv
    rw [h t ht x, real_inner_smul_left, show ⟪∇ g (u t x), v⟫ = 0 from hv, mul_zero]

end TauCeti
