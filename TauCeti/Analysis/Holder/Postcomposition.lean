/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Holder.Bilinear
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Remainder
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

All constants are explicit and global. Coefficients known only near a bounded set are first
multiplied by a cutoff, which makes every derivative bounded.

The estimates are mean value inequalities for maps with Lipschitz derivatives
(`LipschitzWith.norm_add_sub_sub_fderiv_le` and its companions). For the Hölder seminorm of the
remainder `R(x) = G(f x + v x) - G(f x) - DG(f x)(v x)` at two points `x`, `y` one writes
`R(x) - R(y)` as `ψ(f x) - ψ(f y)`, with `ψ(p) = G(p + v x) - G(p) - DG(p)(v x)`, plus the
remainder of the increment `v x - v y` at `f y`. The derivative of `ψ` is a first-order Taylor
remainder of `DG`, of size `L ‖v x‖²` because the second derivative of `G` is symmetric and
`L`-Lipschitz.

The smoothness theorems take `Y` and `Z` in one universe: their proof is an induction on `n` in
which `Z` is replaced by `Y →L[ℝ] Z`.

## Main declarations

* `TauCeti.HolderSpace.compLeft`: postcomposition by a Lipschitz map.
* `TauCeti.HolderSpace.hasFDerivAt_compLeft`: its derivative.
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
open scoped ContDiff NNReal

namespace TauCeti

namespace HolderSpace

/-! ### Postcomposition by a Lipschitz map -/

section Lipschitz

variable {α : ℝ≥0} {X : Type*} [MetricSpace X] {Y Z : Type*} [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [NormedSpace ℝ Z] in
/-- Postcomposing an `α`-Hölder function with a `K`-Lipschitz map multiplies its Hölder constant
by `K`. -/
private theorem holderWith_comp {K : ℝ≥0} (G : Y → Z) (hG : LipschitzWith K G)
    (f : HolderSpace α X Y) : HolderWith (K * nnHolderNorm α (f : X → Y)) α (G ∘ f) :=
  fun x y ↦ by
    rw [Function.comp_apply, Function.comp_apply, ENNReal.coe_mul, mul_assoc]
    exact (hG.edist_le_mul _ _).trans (by gcongr; exact f.holderWith x y)

/-- **Postcomposition** by a `K`-Lipschitz map `G`: the superposition operator `f ↦ G ∘ f` on
bounded `α`-Hölder functions. The composite is bounded and continuous because `G` is Lipschitz,
and `α`-Hölder with `K` times the Hölder constant of `f`. -/
def compLeft {K : ℝ≥0} (G : Y → Z) (hG : LipschitzWith K G) (f : HolderSpace α X Y) :
    HolderSpace α X Z :=
  ofBoundedContinuousFunction (f.toBoundedContinuousFunction.comp G hG) (by
    rw [show ⇑(f.toBoundedContinuousFunction.comp G hG) = G ∘ f from funext fun x ↦ by simp]
    exact (holderWith_comp G hG f).memHolder)

@[simp]
theorem compLeft_apply {K : ℝ≥0} (G : Y → Z) (hG : LipschitzWith K G) (f : HolderSpace α X Y)
    (x : X) : compLeft G hG f x = G (f x) := by
  rw [compLeft, ofBoundedContinuousFunction_apply, BoundedContinuousFunction.comp_apply,
    toBoundedContinuousFunction_apply]

theorem coe_compLeft {K : ℝ≥0} (G : Y → Z) (hG : LipschitzWith K G) (f : HolderSpace α X Y) :
    ⇑(compLeft G hG f) = G ∘ f :=
  funext (compLeft_apply G hG f)

/-- Postcomposition by a `K`-Lipschitz map multiplies the Hölder constant by `K`. -/
theorem holderWith_compLeft {K : ℝ≥0} (G : Y → Z) (hG : LipschitzWith K G)
    (f : HolderSpace α X Y) : HolderWith (K * nnHolderNorm α (f : X → Y)) α (compLeft G hG f) := by
  rw [coe_compLeft]
  exact holderWith_comp G hG f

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
  refine (norm_le_of_norm_le_of_holderWith (M := K * ‖v‖)
    (K := L * ‖v‖₊ * ‖f‖₊ + K * ‖v‖₊) (by positivity) (fun x ↦ ?_)
    (holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_))).trans_eq ?_
  · rw [hw]
    calc ‖G (f x + v x) - G (f x)‖ ≤ K * ‖v x‖ := by
          simpa [dist_eq_norm] using hG.dist_le_mul (f x + v x) (f x)
      _ ≤ K * ‖v‖ := by gcongr; exact v.norm_apply_le x
  · have hf := f.holderWith_nnnorm.dist_le x y
    have hv := v.holderWith_nnnorm.dist_le x y
    rw [dist_eq_norm, hw, hw]
    calc ‖G (f x + v x) - G (f x) - (G (f y + v y) - G (f y))‖
        = ‖(G (f x + v x) - G (f x) - (G (f y + v x) - G (f y))) +
            (G (f y + v x) - G (f y + v y))‖ := by congr 1; abel
      _ ≤ L * ‖v x‖ * ‖f x - f y‖ + K * ‖v x - v y‖ := by
          refine (norm_add_le _ _).trans (add_le_add
            (hL.norm_add_sub_sub_add_sub_le hGd _ _ _) ?_)
          simpa [dist_eq_norm] using hG.dist_le_mul (f y + v x) (f y + v y)
      _ ≤ L * ‖v‖ * (‖f‖ * dist x y ^ (α : ℝ)) + K * (‖v‖ * dist x y ^ (α : ℝ)) := by
          rw [← dist_eq_norm, ← dist_eq_norm]
          gcongr
          · exact v.norm_apply_le x
          · simpa using hf
          · simpa using hv
      _ = _ := by push_cast; ring
  · push_cast
    ring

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
  refine (norm_le_of_norm_le_of_holderWith (M := K' * ‖v‖ ^ 2)
    (K := L * ‖v‖₊ ^ 2 * ‖f‖₊ + K' * ‖v‖₊ ^ 2) (by positivity) (fun x ↦ ?_)
    (holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_))).trans_eq ?_
  · rw [hw]
    calc ‖G (f x + v x) - G (f x) - fderiv ℝ G (f x) (v x)‖ ≤ K' * ‖v x‖ * ‖v x‖ :=
          hG'.norm_add_sub_sub_fderiv_le hGd _ _
      _ ≤ K' * ‖v‖ * ‖v‖ := by gcongr <;> exact v.norm_apply_le x
      _ = K' * ‖v‖ ^ 2 := by ring
  · have hf := f.holderWith_nnnorm.dist_le x y
    have hv := v.holderWith_nnnorm.dist_le x y
    have hvx : ‖v x‖ ≤ ‖v‖ := v.norm_apply_le x
    rw [dist_eq_norm, hw, hw]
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
            (hG'.norm_add_sub_add_sub_fderiv_le hGd _ hvx (v.norm_apply_le y)))
      _ ≤ L * ‖v‖ * ‖v‖ * (‖f‖ * dist x y ^ (α : ℝ)) +
            K' * ‖v‖ * (‖v‖ * dist x y ^ (α : ℝ)) := by
          rw [← dist_eq_norm, ← dist_eq_norm]
          gcongr
          · simpa using hf
          · simpa using hv
      _ = _ := by push_cast; ring
  · push_cast
    ring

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

end Lipschitz

/-! ### Smoothness of postcomposition -/

section Smooth

universe u

variable {α : ℝ≥0} {X : Type*} [MetricSpace X] {Y Z : Type u} [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A `C²` map whose second iterated derivative is bounded has a Lipschitz derivative. -/
private theorem exists_lipschitzWith_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 2 g)
    (hb : ∃ C, ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ C) : ∃ L, LipschitzWith L (fderiv ℝ g) := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C.toNNReal, lipschitzWith_of_nnNorm_fderiv_le
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) fun y ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact (hC y).trans (Real.le_coe_toNNReal C)

/-- **Postcomposition is `C^n`.** If `G` is `C^(n+2)` and its iterated derivatives of orders
`2, …, n + 2` are bounded, then postcomposition by `G` is a `C^n` map of bounded Hölder
functions. -/
theorem contDiff_compLeft {n : ℕ} {K : ℝ≥0} {G : Y → Z} (hG : LipschitzWith K G)
    (hGn : ContDiff ℝ (n + 2 : ℕ) G)
    (hbdd : ∀ i, 2 ≤ i → i ≤ n + 2 → ∃ C, ∀ y, ‖iteratedFDeriv ℝ i G y‖ ≤ C) :
    ContDiff ℝ n (compLeft (α := α) (X := X) G hG) := by
  induction n generalizing Z K with
  | zero =>
    obtain ⟨L, hL⟩ := exists_lipschitzWith_fderiv (by simpa using hGn) (hbdd 2 le_rfl le_rfl)
    exact contDiff_zero.2 (continuous_compLeft hG (hGn.differentiable (by simp)) hL)
  | succ n ih =>
    have hG2 : ContDiff ℝ 2 G := hGn.of_le (by norm_cast; omega)
    obtain ⟨K', hG'⟩ := exists_lipschitzWith_fderiv hG2 (hbdd 2 le_rfl (by omega))
    have hG3 : ContDiff ℝ 2 (fderiv ℝ G) := hGn.fderiv_right (by norm_cast; omega)
    obtain ⟨L, hL⟩ := exists_lipschitzWith_fderiv hG3 (by
      simpa only [norm_iteratedFDeriv_fderiv] using hbdd 3 (by omega) (by omega))
    have hfd : fderiv ℝ (compLeft (α := α) (X := X) G hG) = fun f ↦
        (ContinuousLinearMap.id ℝ (Y →L[ℝ] Z)).compHolder₂ (compLeft (fderiv ℝ G) hG' f) :=
      funext fun f ↦ (hasFDerivAt_compLeft hG hG2 hG' hL f).fderiv
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun f ↦ (hasFDerivAt_compLeft hG hG2 hG' hL f).differentiableAt,
      fun h ↦ absurd h (by simp), ?_⟩
    rw [hfd]
    refine (ContinuousLinearMap.compHolder₂ _).contDiff.comp (ih hG'
      (hGn.fderiv_right (by norm_cast)) fun i hi hin ↦ ?_)
    simpa only [norm_iteratedFDeriv_fderiv] using hbdd (i + 1) (by omega) (by omega)

/-- **Postcomposition by a smooth map is smooth.** If `G` is smooth and its iterated derivatives
of every order at least `2` are bounded, then postcomposition by `G` is a smooth map of bounded
Hölder functions. -/
theorem contDiff_infty_compLeft {K : ℝ≥0} {G : Y → Z} (hG : LipschitzWith K G)
    (hGs : ContDiff ℝ ∞ G) (hbdd : ∀ i, 2 ≤ i → ∃ C, ∀ y, ‖iteratedFDeriv ℝ i G y‖ ≤ C) :
    ContDiff ℝ ∞ (compLeft (α := α) (X := X) G hG) :=
  contDiff_infty.2 fun _ ↦ contDiff_compLeft hG (hGs.of_le (WithTop.coe_le_coe.2 le_top))
    fun i hi _ ↦ hbdd i hi

end Smooth

end HolderSpace

end TauCeti
