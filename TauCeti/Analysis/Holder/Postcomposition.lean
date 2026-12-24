/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Holder.Bilinear
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Topology.MetricSpace.Holder

/-!
# Smooth postcomposition operators on bounded Hölder spaces

For a Lipschitz map `G : Y → Z` between real normed spaces, postcomposition `f ↦ G ∘ f` maps the
Banach space `C^{0,α}(X, Y)` of bounded `α`-Hölder functions (`TauCeti.HolderSpace`) into
`C^{0,α}(X, Z)` (`TauCeti.HolderSpace.compLeft`). This is the superposition, or Nemytskii,
operator of `G`. Nonlinear elliptic problems solved by a contraction on Hölder sources, such as
the Cauchy–Riemann equation `∂bar u = Q(u) ∂u` for pseudoholomorphic discs, evaluate a smooth
coefficient `Q` along the unknown through this operator. This file shows that it is as smooth as
`G` allows, so that the implicit function theorem gives smooth dependence of such solutions on
parameters.

* **Continuity** (`TauCeti.HolderSpace.continuous_compLeft`). If `G` is `K`-Lipschitz and its
  derivative is `L`-Lipschitz, then
  `‖G ∘ (f + v) - G ∘ f‖ ≤ (2 K + L ‖f‖) ‖v‖`
  (`TauCeti.HolderSpace.norm_compLeft_add_sub_compLeft_le`). A Lipschitz `G` alone does not
  suffice: the Hölder seminorm of `G ∘ (f + v) - G ∘ f` involves the variation of the difference
  quotients of `G` along `f`.
* **Differentiability** (`TauCeti.HolderSpace.hasFDerivAt_compLeft`). If `G` is `C²`, its first
  derivative is `K'`-Lipschitz and its second derivative is `L`-Lipschitz, then the derivative of
  the operator at `f` is `v ↦ (x ↦ DG(f x) (v x))`, the pointwise application of the Hölder field
  `DG ∘ f` of linear maps (`ContinuousLinearMap.compHolder₂`), with the quadratic remainder bound
  `‖G ∘ (f + v) - G ∘ f - DG(f) v‖ ≤ (2 K' + L ‖f‖) ‖v‖²`
  (`TauCeti.HolderSpace.norm_compLeft_add_sub_compLeft_sub_le`).
* **Smoothness** (`TauCeti.HolderSpace.contDiff_compLeft`,
  `TauCeti.HolderSpace.contDiff_infty_compLeft`). If `G` is `C^(n+2)` with bounded derivatives of
  orders `2, …, n + 2`, the operator is `C^n`; a smooth `G` with bounded derivatives of every order
  `≥ 2` gives a smooth operator. The derivative of the operator of `G` is the operator of `DG`
  followed by a continuous linear map, which gives the induction on `n`.

* **Localization** (`TauCeti.HolderSpace.exists_contDiff_eventually_apply_eq`). If `Y` is
  finite-dimensional and `G` is only assumed `C^(n+2)` at the points of the closure of the values
  of one field `f₀`, then near `f₀` postcomposition by `G` is the restriction of a `C^n` operator:
  replace `G` by a compactly supported representative
  (`IsCompact.exists_contDiff_hasCompactSupport_eqOn_thickening`). Its derivative at `f₀` is again
  `v ↦ (x ↦ DG(f₀ x) (v x))` (`TauCeti.HolderSpace.fderiv_apply_of_eventually_apply_eq`).

All constants of the first three results are explicit and global.

The estimates are mean value inequalities for maps with Lipschitz derivatives
(`LipschitzWith.norm_add_sub_sub_fderiv_le` and its companions, the second-difference estimate
`Convex.norm_image_sub_sub_sub_le_of_norm_fderiv_le` and the linearization bound
`TauCeti.norm_sub_sub_le_of_holderOnWith`). For the Hölder seminorm of the
remainder `R(x) = G(f x + v x) - G(f x) - DG(f x)(v x)` at two points `x`, `y` one writes
`R(x) - R(y)` as `ψ(f x) - ψ(f y)`, with `ψ(p) = G(p + v x) - G(p) - DG(p)(v x)`, plus the
remainder of the increment `v x - v y` at `f y`. The derivative of `ψ` is a first-order Taylor
remainder of `DG`, of size `L ‖v x‖²` because the second derivative of `G` is symmetric and
`L`-Lipschitz.

The smoothness theorems are proved by an induction on `n` in which `Z` is replaced by
`Y →L[ℝ] Z`, so that induction takes `Y` and `Z` in one universe. The theorems themselves have no
universe restriction: they lift `Y` and `Z` to a common universe through `ULift` linear isometries.

## Main declarations

* `TauCeti.HolderSpace.compLeft`: postcomposition by a Lipschitz map.
* `TauCeti.HolderSpace.hasFDerivAt_compLeft`, `TauCeti.HolderSpace.fderiv_compLeft`: its
  derivative.
* `TauCeti.HolderSpace.contDiff_compLeft`: its `C^n` regularity.

## References

* R. de la Llave and R. Obaya, *Regularity of the composition operator in spaces of Hölder
  functions*, Discrete Contin. Dynam. Systems **5** (1999), 157–184.
* J. Appell and P. P. Zabrejko, *Nonlinear Superposition Operators*, Cambridge Tracts in
  Mathematics 95, Cambridge University Press, 1990, Chapter 7.
-/

public section

noncomputable section

open Asymptotics Filter Metric Set
open scoped ContDiff NNReal Topology

namespace TauCeti

namespace HolderSpace

/-! ### Postcomposition by a Lipschitz map -/

section Lipschitz

variable {α : ℝ≥0} {X : Type*} [MetricSpace X] {Y Z : Type*} [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Postcomposition** by a `K`-Lipschitz map `G`: the superposition operator `f ↦ G ∘ f` on
bounded `α`-Hölder functions. The composite is bounded and continuous because `G` is Lipschitz,
and `α`-Hölder with `K` times the Hölder constant of `f`. -/
def compLeft {K : ℝ≥0} (G : Y → Z) (hG : LipschitzWith K G) (f : HolderSpace α X Y) :
    HolderSpace α X Z :=
  ofBoundedContinuousFunction (f.toBoundedContinuousFunction.comp G hG) (by
    rw [show ⇑(f.toBoundedContinuousFunction.comp G hG) = G ∘ f from funext fun x ↦ by simp]
    simpa using (hG.holderWith.comp f.holderWith).memHolder)

@[simp]
theorem compLeft_apply {K : ℝ≥0} (G : Y → Z) (hG : LipschitzWith K G) (f : HolderSpace α X Y)
    (x : X) : compLeft G hG f x = G (f x) := by
  simp [compLeft]

theorem coe_compLeft {K : ℝ≥0} (G : Y → Z) (hG : LipschitzWith K G) (f : HolderSpace α X Y) :
    ⇑(compLeft G hG f) = G ∘ f :=
  funext (compLeft_apply G hG f)

/-- Postcomposition by a `K`-Lipschitz map multiplies the Hölder constant by `K`. -/
theorem holderWith_compLeft {K : ℝ≥0} (G : Y → Z) (hG : LipschitzWith K G)
    (f : HolderSpace α X Y) : HolderWith (K * nnHolderNorm α (f : X → Y)) α (compLeft G hG f) := by
  rw [coe_compLeft]
  simpa using hG.holderWith.comp f.holderWith

/-- Postcomposition by a `K`-Lipschitz map `G` has norm at most `‖G 0‖ + K ‖f‖`. -/
theorem norm_compLeft_le {K : ℝ≥0} (G : Y → Z) (hG : LipschitzWith K G)
    (f : HolderSpace α X Y) : ‖compLeft G hG f‖ ≤ ‖G 0‖ + K * ‖f‖ := by
  refine (norm_le_of_norm_le_of_holderWith
    (M := ‖G 0‖ + K * ‖f.toBoundedContinuousFunction‖) (K := K * nnHolderNorm α (f : X → Y))
    (by positivity) (fun x ↦ ?_) (holderWith_compLeft G hG f)).trans_eq ?_
  · calc ‖compLeft G hG f x‖ ≤ ‖G 0‖ + ‖G (f x) - G 0‖ := by
          rw [compLeft_apply]
          exact norm_le_insert' _ _
      _ ≤ ‖G 0‖ + K * ‖f x‖ := by
          gcongr
          simpa [dist_eq_norm] using hG.dist_le_mul (f x) 0
      _ ≤ ‖G 0‖ + K * ‖f.toBoundedContinuousFunction‖ := by
          gcongr
          simpa using f.toBoundedContinuousFunction.norm_coe_le_norm x
  · rw [norm_def f, coe_toBoundedContinuousFunction]
    push_cast
    ring

/-- **The increment of postcomposition.** If `G` is `K`-Lipschitz and differentiable with
`L`-Lipschitz derivative, then `‖G ∘ (f + v) - G ∘ f‖ ≤ (2 K + L ‖f‖) ‖v‖`. -/
theorem norm_compLeft_add_sub_compLeft_le {K L : ℝ≥0} {G : Y → Z} (hG : LipschitzWith K G)
    (hGd : Differentiable ℝ G) (hL : LipschitzWith L (fderiv ℝ G)) (f v : HolderSpace α X Y) :
    ‖compLeft G hG (f + v) - compLeft G hG f‖ ≤ (2 * K + L * ‖f‖) * ‖v‖ := by
  have hw : ∀ x, (compLeft G hG (f + v) - compLeft G hG f) x = G (f x + v x) - G (f x) :=
    fun x ↦ by simp
  refine (norm_le_of_norm_le_of_norm_sub_le (M := K * ‖v‖) (C := L * ‖v‖ * ‖f‖ + K * ‖v‖)
    (by positivity) (by positivity) (fun x ↦ ?_) (fun x y ↦ ?_)).trans_eq (by ring)
  · rw [hw]
    calc ‖G (f x + v x) - G (f x)‖ ≤ K * ‖v x‖ := by
          simpa [dist_eq_norm] using hG.dist_le_mul (f x + v x) (f x)
      _ ≤ K * ‖v‖ := by gcongr; exact v.norm_apply_le x
  · have hf := f.holderWith_nnnorm.dist_le x y
    have hv := v.holderWith_nnnorm.dist_le x y
    rw [hw, hw]
    calc ‖G (f x + v x) - G (f x) - (G (f y + v y) - G (f y))‖
        ≤ K * ‖v x - v y‖ + L * ‖v y‖ * ‖f x - f y‖ :=
          convex_univ.norm_image_sub_sub_sub_le_of_norm_fderiv_le (fun z _ ↦ hGd z)
            (fun z _ ↦ norm_fderiv_le_of_lipschitz ℝ hG)
            (fun z _ w _ ↦ by simpa [dist_eq_norm] using hL.dist_le_mul z w)
            (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _)
      _ ≤ K * (‖v‖ * dist x y ^ (α : ℝ)) + L * ‖v‖ * (‖f‖ * dist x y ^ (α : ℝ)) := by
          rw [← dist_eq_norm, ← dist_eq_norm]
          gcongr
          · simpa using hv
          · exact v.norm_apply_le y
          · simpa using hf
      _ = _ := by ring

/-- **Continuity of postcomposition.** Postcomposition by a `K`-Lipschitz differentiable map
whose derivative is Lipschitz is continuous on bounded Hölder functions. -/
theorem continuous_compLeft {K L : ℝ≥0} {G : Y → Z} (hG : LipschitzWith K G)
    (hGd : Differentiable ℝ G) (hL : LipschitzWith L (fderiv ℝ G)) :
    Continuous (compLeft (α := α) (X := X) G hG) :=
  continuous_iff_continuousAt.2 fun f ↦
    continuousAt_of_locally_lipschitz zero_lt_one (2 * K + L * ‖f‖) fun g _ ↦ by
      simpa [dist_eq_norm] using norm_compLeft_add_sub_compLeft_le hG hGd hL f (g - f)

/-- **The quadratic remainder of postcomposition.** If `G` is `C²`, its derivative is
`K'`-Lipschitz and its second derivative is `L`-Lipschitz, then the remainder of the
linearization `v ↦ (x ↦ DG(f x) (v x))` satisfies
`‖G ∘ (f + v) - G ∘ f - DG(f) v‖ ≤ (2 K' + L ‖f‖) ‖v‖²`. -/
theorem norm_compLeft_add_sub_compLeft_sub_le {K K' L : ℝ≥0} {G : Y → Z}
    (hG : LipschitzWith K G) (hG2 : ContDiff ℝ 2 G) (hG' : LipschitzWith K' (fderiv ℝ G))
    (hL : LipschitzWith L (fderiv ℝ (fderiv ℝ G))) (f v : HolderSpace α X Y) :
    ‖compLeft G hG (f + v) - compLeft G hG f -
        (ContinuousLinearMap.id ℝ (Y →L[ℝ] Z)).compHolder₂ (compLeft (fderiv ℝ G) hG' f) v‖ ≤
      (2 * K' + L * ‖f‖) * ‖v‖ ^ 2 := by
  have hGd : Differentiable ℝ G := hG2.differentiable (by simp)
  have hw : ∀ x, (compLeft G hG (f + v) - compLeft G hG f -
      (ContinuousLinearMap.id ℝ (Y →L[ℝ] Z)).compHolder₂ (compLeft (fderiv ℝ G) hG' f) v) x =
        G (f x + v x) - G (f x) - fderiv ℝ G (f x) (v x) := fun x ↦ by simp
  refine (norm_le_of_norm_le_of_norm_sub_le (M := K' * ‖v‖ ^ 2)
    (C := L * ‖v‖ ^ 2 * ‖f‖ + K' * ‖v‖ ^ 2) (by positivity) (by positivity) (fun x ↦ ?_)
    (fun x y ↦ ?_)).trans_eq (by ring)
  · rw [hw]
    calc ‖G (f x + v x) - G (f x) - fderiv ℝ G (f x) (v x)‖ ≤ K' * ‖v x‖ * ‖v x‖ :=
          hG'.norm_add_sub_sub_fderiv_le hGd _ _
      _ ≤ K' * ‖v‖ * ‖v‖ := by gcongr <;> exact v.norm_apply_le x
      _ = K' * ‖v‖ ^ 2 := by ring
  · have hf := f.holderWith_nnnorm.dist_le x y
    have hv := v.holderWith_nnnorm.dist_le x y
    have hvx : ‖v x‖ ≤ ‖v‖ := v.norm_apply_le x
    have hlin := norm_sub_sub_le_of_holderOnWith (x := f y) (R := ‖v‖) (u := f y + v x)
      (v := f y + v y) (fun z _ ↦ (hGd z).hasFDerivAt.hasFDerivWithinAt)
      (hG'.holderWith.holderOnWith _) (by simpa using hvx) (by simpa using v.norm_apply_le y)
    rw [hw, hw]
    calc ‖G (f x + v x) - G (f x) - fderiv ℝ G (f x) (v x) -
          (G (f y + v y) - G (f y) - fderiv ℝ G (f y) (v y))‖
        = ‖(G (f x + v x) - G (f x) - fderiv ℝ G (f x) (v x) -
              (G (f y + v x) - G (f y) - fderiv ℝ G (f y) (v x))) +
            (G (f y + v x) - G (f y + v y) - fderiv ℝ G (f y) (v x - v y))‖ := by
          rw [map_sub]
          congr 1
          abel
      _ ≤ L * ‖v x‖ * ‖v x‖ * ‖f x - f y‖ + K' * ‖v‖ * ‖v x - v y‖ :=
          (norm_add_le _ _).trans (add_le_add
            (hL.norm_add_sub_sub_fderiv_sub_add_sub_sub_fderiv_le hG2 _ _ _)
            (by simpa [add_sub_add_left_eq_sub] using hlin))
      _ ≤ L * ‖v‖ * ‖v‖ * (‖f‖ * dist x y ^ (α : ℝ)) +
            K' * ‖v‖ * (‖v‖ * dist x y ^ (α : ℝ)) := by
          rw [← dist_eq_norm, ← dist_eq_norm]
          gcongr
          · simpa using hf
          · simpa using hv
      _ = _ := by ring

/-- **The derivative of postcomposition.** If `G` is `C²`, its derivative is Lipschitz and its
second derivative is Lipschitz, then postcomposition by `G` is differentiable on bounded Hölder
functions, and its derivative at `f` is the pointwise application `v ↦ (x ↦ DG(f x) (v x))` of
the Hölder field `DG ∘ f`. -/
theorem hasFDerivAt_compLeft {K K' L : ℝ≥0} {G : Y → Z} (hG : LipschitzWith K G)
    (hG2 : ContDiff ℝ 2 G) (hG' : LipschitzWith K' (fderiv ℝ G))
    (hL : LipschitzWith L (fderiv ℝ (fderiv ℝ G))) (f : HolderSpace α X Y) :
    HasFDerivAt (compLeft (α := α) (X := X) G hG)
      ((ContinuousLinearMap.id ℝ (Y →L[ℝ] Z)).compHolder₂ (compLeft (fderiv ℝ G) hG' f)) f := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (IsBigO.of_bound (2 * K' + L * ‖f‖) (Eventually.of_forall fun v ↦ ?_)).trans_isLittleO
    (isLittleO_norm_pow_id one_lt_two)
  simpa using norm_compLeft_add_sub_compLeft_sub_le hG hG2 hG' hL f v

/-- Postcomposition by a `C²` map with Lipschitz first and second derivatives is differentiable
on bounded Hölder functions. -/
theorem differentiable_compLeft {K K' L : ℝ≥0} {G : Y → Z} (hG : LipschitzWith K G)
    (hG2 : ContDiff ℝ 2 G) (hG' : LipschitzWith K' (fderiv ℝ G))
    (hL : LipschitzWith L (fderiv ℝ (fderiv ℝ G))) :
    Differentiable ℝ (compLeft (α := α) (X := X) G hG) :=
  fun f ↦ (hasFDerivAt_compLeft hG hG2 hG' hL f).differentiableAt

/-- The derivative of postcomposition by `G` at `f` is the pointwise application of the Hölder
field `DG ∘ f`. -/
theorem fderiv_compLeft {K K' L : ℝ≥0} {G : Y → Z} (hG : LipschitzWith K G)
    (hG2 : ContDiff ℝ 2 G) (hG' : LipschitzWith K' (fderiv ℝ G))
    (hL : LipschitzWith L (fderiv ℝ (fderiv ℝ G))) :
    fderiv ℝ (compLeft (α := α) (X := X) G hG) = fun f ↦
      (ContinuousLinearMap.id ℝ (Y →L[ℝ] Z)).compHolder₂ (compLeft (fderiv ℝ G) hG' f) :=
  funext fun f ↦ (hasFDerivAt_compLeft hG hG2 hG' hL f).fderiv

end Lipschitz

/-! ### Smoothness of postcomposition -/

section Smooth

universe u v w

variable {α : ℝ≥0} {X : Type*} [MetricSpace X] {Y : Type v} {Z : Type w} [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Smoothness of postcomposition between spaces in one universe, where the induction replaces `Z`
by `Y →L[ℝ] Z`. The public statement `contDiff_compLeft` has no universe restriction. -/
private theorem contDiff_compLeft_aux {Y Z : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ} {K : ℝ≥0} {G : Y → Z} (hG : LipschitzWith K G)
    (hGn : ContDiff ℝ (n + 2 : ℕ) G)
    (hbdd : ∀ i, 2 ≤ i → i ≤ n + 2 → ∃ C, ∀ y, ‖iteratedFDeriv ℝ i G y‖ ≤ C) :
    ContDiff ℝ n (compLeft (α := α) (X := X) G hG) := by
  induction n generalizing Z K with
  | zero =>
    obtain ⟨L, hL⟩ := ContDiff.exists_lipschitzWith_fderiv (by simpa using hGn)
      (hbdd 2 le_rfl le_rfl)
    exact contDiff_zero.2 (continuous_compLeft hG (hGn.differentiable (by simp)) hL)
  | succ n ih =>
    have hG2 : ContDiff ℝ 2 G := hGn.of_le (by norm_cast; omega)
    obtain ⟨K', hG'⟩ := hG2.exists_lipschitzWith_fderiv (hbdd 2 le_rfl (by omega))
    have hG3 : ContDiff ℝ 2 (fderiv ℝ G) := hGn.fderiv_right (by norm_cast; omega)
    obtain ⟨L, hL⟩ := hG3.exists_lipschitzWith_fderiv (by
      simpa only [norm_iteratedFDeriv_fderiv] using hbdd 3 (by omega) (by omega))
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨differentiable_compLeft hG hG2 hG' hL, fun h ↦ absurd h (by simp), ?_⟩
    rw [fderiv_compLeft hG hG2 hG' hL]
    refine (ContinuousLinearMap.compHolder₂ _).contDiff.comp (ih hG'
      (hGn.fderiv_right (by norm_cast)) fun i hi hin ↦ ?_)
    simpa only [norm_iteratedFDeriv_fderiv] using hbdd (i + 1) (by omega) (by omega)

/-- **Postcomposition is `C^n`.** If `G` is `C^(n+2)` and its iterated derivatives of orders
`2, …, n + 2` are bounded, then postcomposition by `G` is a `C^n` map of bounded Hölder
functions. -/
theorem contDiff_compLeft {n : ℕ} {K : ℝ≥0} {G : Y → Z} (hG : LipschitzWith K G)
    (hGn : ContDiff ℝ (n + 2 : ℕ) G)
    (hbdd : ∀ i, 2 ≤ i → i ≤ n + 2 → ∃ C, ∀ y, ‖iteratedFDeriv ℝ i G y‖ ≤ C) :
    ContDiff ℝ n (compLeft (α := α) (X := X) G hG) := by
  -- Lift both spaces to a common universe by linear isometries.
  let eY : ULift.{w} Y ≃ₗᵢ[ℝ] Y := LinearIsometryEquiv.ulift ℝ Y
  let eZ : ULift.{v} Z ≃ₗᵢ[ℝ] Z := LinearIsometryEquiv.ulift ℝ Z
  have hG₁ : LipschitzWith K (eZ.symm ∘ G ∘ eY) := by
    simpa using eZ.symm.lipschitzWith.comp (hG.comp eY.lipschitzWith)
  have h := contDiff_compLeft_aux (α := α) (X := X) hG₁
    (eZ.symm.contDiff.comp (hGn.comp eY.contDiff)) fun i hi hin ↦ by
      obtain ⟨C, hC⟩ := hbdd i hi hin
      refine ⟨C, fun y ↦ ?_⟩
      rw [eZ.symm.norm_iteratedFDeriv_comp_left, eY.norm_iteratedFDeriv_comp_right]
      exact hC _
  convert ((compLeftL (α := α) (X := X) (eZ : ULift.{v} Z →L[ℝ] Z)).contDiff.comp h).comp
    (compLeftL (α := α) (X := X) (eY.symm : Y →L[ℝ] ULift.{w} Y)).contDiff using 1
  ext f x
  simp

/-- **Postcomposition by a smooth map is smooth.** If `G` is smooth and its iterated derivatives
of every order at least `2` are bounded, then postcomposition by `G` is a smooth map of bounded
Hölder functions. -/
theorem contDiff_infty_compLeft {K : ℝ≥0} {G : Y → Z} (hG : LipschitzWith K G)
    (hGs : ContDiff ℝ ∞ G) (hbdd : ∀ i, 2 ≤ i → ∃ C, ∀ y, ‖iteratedFDeriv ℝ i G y‖ ≤ C) :
    ContDiff ℝ ∞ (compLeft (α := α) (X := X) G hG) :=
  contDiff_infty.2 fun _ ↦ contDiff_compLeft hG (hGs.of_le (WithTop.coe_le_coe.2 le_top))
    fun i hi _ ↦ hbdd i hi

end Smooth

/-! ### Postcomposition by a map smooth near the values of a field -/

section Local

variable {α : ℝ≥0} {X : Type*} [MetricSpace X] {Y Z : Type*} [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem isCompact_closure_range [FiniteDimensional ℝ Y] (f : HolderSpace α X Y) :
    IsCompact (closure (range f)) := by
  have : ProperSpace Y := FiniteDimensional.proper_real Y
  refine (isBounded_iff_forall_norm_le.2 ⟨‖f‖, ?_⟩).isCompact_closure
  rintro _ ⟨x, rfl⟩
  exact f.norm_apply_le x

/-- If `U` is a neighbourhood of the closure of the values of a bounded Hölder function `f₀` in a
finite-dimensional space, then every `f` close to `f₀` in the Hölder norm has all its values
in `U`. -/
theorem eventually_forall_apply_mem [FiniteDimensional ℝ Y] (f₀ : HolderSpace α X Y) {U : Set Y}
    (hU : U ∈ 𝓝ˢ (closure (range f₀))) : ∀ᶠ f in 𝓝 f₀, ∀ x, f x ∈ U := by
  obtain ⟨V, hVo, hKV, hVU⟩ := mem_nhdsSet_iff_exists.1 hU
  obtain ⟨δ, hδ, hsub⟩ := f₀.isCompact_closure_range.exists_thickening_subset_open hVo hKV
  filter_upwards [ball_mem_nhds f₀ hδ] with f hf x
  refine hVU (hsub (mem_thickening_iff.2 ⟨f₀ x, subset_closure (mem_range_self x), ?_⟩))
  rw [dist_eq_norm, ← sub_apply]
  exact ((f - f₀).norm_apply_le x).trans_lt (mem_ball_iff_norm.1 hf)

/-- **Postcomposition by a map defined near the values of a field.** Let `f₀` be a bounded
Hölder function with values in a finite-dimensional space, and let `G` be `C^(n+2)` at every point
of the closure of its values. Then `f ↦ G ∘ f` is, for `f` near `f₀`, the restriction of a `C^n`
map of bounded Hölder functions. No growth or Lipschitz condition is imposed on `G`. -/
theorem exists_contDiff_eventually_apply_eq [FiniteDimensional ℝ Y] {n : ℕ} {G : Y → Z}
    (f₀ : HolderSpace α X Y)
    (hG : ∀ y ∈ closure (range f₀), ContDiffAt ℝ (n + 2 : ℕ) G y) :
    ∃ T : HolderSpace α X Y → HolderSpace α X Z, ContDiff ℝ n T ∧
      ∀ᶠ f in 𝓝 f₀, ∀ x, T f x = G (f x) := by
  obtain ⟨g, δ, hδ, hg, hgc, hgG⟩ :=
    f₀.isCompact_closure_range.exists_contDiff_hasCompactSupport_eqOn_thickening (n + 2) hG
  obtain ⟨K, hgK⟩ := hg.lipschitzWith_of_hasCompactSupport hgc (by simp)
  obtain ⟨C, -, hC⟩ := hgc.exists_bound_iteratedFDeriv_of_contDiff hg
  refine ⟨compLeft g hgK, contDiff_compLeft hgK hg fun i _ hi ↦ ⟨C, hC i hi⟩, ?_⟩
  filter_upwards [f₀.eventually_forall_apply_mem
    (isOpen_thickening.mem_nhdsSet.2 (self_subset_thickening hδ _))] with f hf x
  rw [compLeft_apply, hgG (hf x)]

/-- If a differentiable operator `T` of bounded Hölder functions is postcomposition by `G` near
`f₀`, then its derivative at `f₀` is `h ↦ (x ↦ DG(f₀ x) (h x))`. -/
theorem fderiv_apply_of_eventually_apply_eq {G : Y → Z} {f₀ : HolderSpace α X Y}
    {T : HolderSpace α X Y → HolderSpace α X Z} (hT : DifferentiableAt ℝ T f₀)
    (hTG : ∀ᶠ f in 𝓝 f₀, ∀ x, T f x = G (f x)) {x : X} (hG : DifferentiableAt ℝ G (f₀ x))
    (h : HolderSpace α X Y) : fderiv ℝ T f₀ h x = fderiv ℝ G (f₀ x) (h x) := by
  have h₁ : HasFDerivAt (fun f ↦ evalCLM x (T f)) (evalCLM x ∘L fderiv ℝ T f₀) f₀ :=
    (evalCLM x).hasFDerivAt.comp f₀ hT.hasFDerivAt
  have h₂ : HasFDerivAt (fun f ↦ G (evalCLM x f)) (fderiv ℝ G (f₀ x) ∘L evalCLM x) f₀ :=
    HasFDerivAt.comp f₀ (by simpa using hG.hasFDerivAt) (evalCLM x).hasFDerivAt
  have h₃ := h₁.unique (h₂.congr_of_eventuallyEq (hTG.mono fun f hf ↦ by simp [hf x]))
  simpa using DFunLike.congr_fun h₃ h

end Local

end HolderSpace

end TauCeti
