/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.Distribution
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.TestFunction.Translation
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.Order
import TauCeti.Analysis.Distribution.TestFunction.Convergence
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Integral.ComapSubtype
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Monoid
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Regularization of distributions

For a distribution `T` on an open set `Ω` and a test function `ρ`, the **regularization**
`T.translatePairing ρ` is the function `x ↦ T (ρ (· - x))`, defined at every `x` for which the
translate `ρ (· - x)` is supported in `Ω`; it is the convolution of `T` with the reflection
`ρ (- ·)` of `ρ`. This file shows that it is smooth on the open set of such `x`, with derivatives
given by the distributional derivatives of `T`:

`∂_v (x ↦ T (ρ (· - x))) = x ↦ (∂_v T) (ρ (· - x))`.

Consequently, if every distributional derivative of `T` vanishes, the regularization is constant
on each preconnected open set of admissible translations. This is the regularization step in the
classical proof that a distribution whose derivatives all vanish on a connected open set is a
constant multiple of Lebesgue measure. The admissible translations form an open set by
`IsCompact.isOpen_setOf_mapsTo_add`, since `ρ` has compact support.

Integrating the regularization against an integrable compactly supported function `f` gives `T`
applied to the convolution `f ⋆ ρ`, so regularizations recover `T` as the kernel `ρ` shrinks. This
commutes `T` with an integral of test functions. On tests supported in a fixed compact set, `T` is
bounded by finitely many derivatives, hence by the sup norm of a jet with values in a Banach space;
by Hahn–Banach each scalar functional of `T` extends continuously to that space, where it commutes
with the Bochner integral. The same argument passes `T` under any integral `∫ f y dμ` of test
functions over a compact parameter space, supported in a common compact set and with jointly
continuous derivatives, such as the Fourier integral `φ ∫ ψ η e_η dη` of modulated cutoffs.

Differentiability rests on the finite order of a distribution on each compact set,
`Distribution.exists_norm_apply_le` from `TauCeti.Analysis.Distribution.Order`: the first-order
Taylor remainder of `x ↦ ρ (· - x)` is supported in a fixed compact set and all of its
derivatives are `o(‖h‖)` uniformly, so its image under `T` is `o(‖h‖)` as well.

## Main declarations

* `Distribution.translatePairing`: the regularization `x ↦ T (ρ (· - x))`.
* `Distribution.fderiv_translatePairing_apply`: the derivative identity.
* `Distribution.translatePairing_iteratedLineDerivOp`: moving iterated directional derivatives
  from `T` onto the kernel `ρ`.
* `Distribution.iteratedFDerivAlong_translatePairing`,
  `Distribution.iteratedFDerivAlong_translatePairing_eq`: iterated directional derivatives of the
  regularization are given by `(∂^{vs.get} T).translatePairing ρ`, equivalently by pairing `T` with
  the derivatives of `z ↦ ρ (y - z)`.
* `Distribution.contDiffOn_translatePairing`: the regularization is smooth.
* `Distribution.translatePairing_eq_of_lineDerivOp_eq_zero`: if all derivatives of `T` vanish,
  the regularization is constant on preconnected open sets of admissible translations.
* `Distribution.apply_eq_integral_smul_translatePairing`: pairing the regularization with an
  integrable compactly supported `f` is `T` applied to the convolution `f ⋆ ρ`,
  `T (f ⋆ ρ) = ∫ f y • T (ρ (· - y)) dy`.
* `Distribution.apply_eq_integral_of_continuous_iteratedFDeriv`: `T (∫ f y dμ) = ∫ T (f y) dμ` for
  a compact-parameter family of test functions with jointly continuous derivatives, and its
  complex form `Distribution.complexPairing_eq_integral_of_continuous_iteratedFDeriv`.

## References

* [L. Hörmander, *The Analysis of Linear Partial Differential Operators I*][hormander2003],
  §2.1 for the local order estimate and Theorem 4.1.1 for the smoothness of regularizations and
  their derivatives.
-/

public section

noncomputable section

open Set Filter Topology TopologicalSpace TestFunction LineDeriv Metric
open scoped Distributions ContDiff

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω V : Opens E}

/-- The translate `ρ (· - x)` of a test function, as a test function on `Ω` when it is supported
there. -/
private def translateOfMapsTo (ρ : 𝓓(V, ℝ)) {x : E} (h : MapsTo (· + x) (tsupport ρ) Ω) :
    𝓓(Ω, ℝ) :=
  TauCeti.translateTestFunction
    (V := ⟨(· + x) ⁻¹' Ω, Ω.isOpen.preimage (continuous_add_const x)⟩) (mapsTo_preimage _ _)
    ⟨ρ, ρ.contDiff, ρ.hasCompactSupport, h⟩

private theorem translateOfMapsTo_apply (ρ : 𝓓(V, ℝ)) {x : E}
    (h : MapsTo (· + x) (tsupport ρ) Ω) (y : E) : translateOfMapsTo ρ h y = ρ (y - x) := by
  rw [translateOfMapsTo, TauCeti.translateTestFunction_apply]
  exact congrFun coe_mk (y - x)

/-- The regularization of a distribution `T` by a test function `ρ`: the function
`x ↦ T (ρ (· - x))`. Its value at `x` is `T` applied to the translate of `ρ` by `x` when this
translate is supported in `Ω`, and `0` otherwise. It is the convolution of `T` with the
reflection `ρ (- ·)` of `ρ`. -/
def translatePairing (T : 𝓓'(Ω, F)) (ρ : 𝓓(V, ℝ)) (x : E) : F :=
  open Classical in
  if h : MapsTo (· + x) (tsupport ρ) Ω then T (translateOfMapsTo ρ h) else 0

/-- The regularization at `x` is `T` applied to any test function on `Ω` which is the translate
of `ρ` by `x`. -/
theorem translatePairing_eq (T : 𝓓'(Ω, F)) {ρ : 𝓓(V, ℝ)} {x : E} {φ : 𝓓(Ω, ℝ)}
    (hφ : ∀ y, φ y = ρ (y - x)) : T.translatePairing ρ x = T φ := by
  have h : MapsTo (· + x) (tsupport ρ) Ω := by
    intro z hz
    apply φ.tsupport_subset
    rw [show (φ : E → ℝ) = fun y => ρ (y - x) from funext hφ, TauCeti.tsupport_comp_sub_right]
    simpa using hz
  simp only [translatePairing, h, ↓reduceDIte]
  congr 1
  ext y
  rw [translateOfMapsTo_apply, hφ]

/-- The regularization vanishes where the translate of `ρ` is not supported in `Ω`. -/
theorem translatePairing_eq_zero_of_not_mapsTo (T : 𝓓'(Ω, F)) {ρ : 𝓓(V, ℝ)} {x : E}
    (h : ¬MapsTo (· + x) (tsupport ρ) Ω) : T.translatePairing ρ x = 0 := by
  simp [translatePairing, h]

/-- The regularization of the zero distribution vanishes. -/
@[simp]
theorem translatePairing_zero (ρ : 𝓓(V, ℝ)) :
    (0 : 𝓓'(Ω, F)).translatePairing ρ = 0 := by
  ext x
  simp [translatePairing]

/-- The regularization by the zero test function vanishes. -/
@[simp]
theorem translatePairing_zero_kernel (T : 𝓓'(Ω, F)) :
    T.translatePairing (0 : 𝓓(V, ℝ)) = 0 := by
  funext x
  by_cases hx : MapsTo (· + x) (tsupport (0 : 𝓓(V, ℝ))) Ω
  · rw [translatePairing_eq T (φ := 0) fun y => by simp]
    simp
  · exact translatePairing_eq_zero_of_not_mapsTo T hx

/-- Regularization commutes with scalar multiplication of the kernel. -/
@[simp]
theorem translatePairing_smul_kernel (T : 𝓓'(Ω, F)) (c : ℝ) (ρ : 𝓓(V, ℝ)) :
    T.translatePairing (c • ρ) = c • T.translatePairing ρ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  ext x
  have hsupp : tsupport ⇑(c • ρ) = tsupport ⇑ρ := by
    rw [FunLike.coe_smul]
    exact congrArg closure (Function.support_const_smul_of_ne_zero c (ρ : E → ℝ) hc)
  by_cases hx : MapsTo (· + x) (tsupport ⇑ρ) Ω
  · rw [Pi.smul_apply,
      translatePairing_eq T (φ := c • translateOfMapsTo ρ hx) fun y => by
        simp [translateOfMapsTo_apply],
      translatePairing_eq T (translateOfMapsTo_apply ρ hx), map_smul]
  · rw [Pi.smul_apply,
      translatePairing_eq_zero_of_not_mapsTo T (by rwa [hsupp]),
      translatePairing_eq_zero_of_not_mapsTo T hx, smul_zero]

/-- Regularization commutes with negation of the kernel. -/
@[simp]
theorem translatePairing_neg_kernel (T : 𝓓'(Ω, F)) (ρ : 𝓓(V, ℝ)) :
    T.translatePairing (-ρ) = -T.translatePairing ρ := by
  simpa using T.translatePairing_smul_kernel (-1) ρ

/-- Regularization is additive in the distribution. -/
@[simp]
theorem translatePairing_add (T S : 𝓓'(Ω, F)) (ρ : 𝓓(V, ℝ)) :
    (T + S).translatePairing ρ = T.translatePairing ρ + S.translatePairing ρ := by
  ext x
  by_cases h : MapsTo (· + x) (tsupport ρ) Ω <;> simp [translatePairing, h]

/-- Regularization commutes with scalar multiplication of the distribution. -/
@[simp]
theorem translatePairing_smul {M : Type*} [Monoid M] [DistribMulAction M F] [SMulCommClass ℝ M F]
    [ContinuousConstSMul M F] (c : M) (T : 𝓓'(Ω, F)) (ρ : 𝓓(V, ℝ)) :
    (c • T).translatePairing ρ = c • T.translatePairing ρ := by
  ext x
  by_cases h : MapsTo (· + x) (tsupport ρ) Ω <;> simp [translatePairing, h]

/-- The translate `ρ (· - x)` has the translated topological support. -/
private theorem tsupport_translateOfMapsTo (ρ : 𝓓(V, ℝ)) {x : E}
    (h : MapsTo (· + x) (tsupport ρ) Ω) :
    tsupport (translateOfMapsTo ρ h) = (· - x) ⁻¹' tsupport ρ := by
  rw [show (translateOfMapsTo ρ h : E → ℝ) = fun y => ρ (y - x) from
    funext (translateOfMapsTo_apply ρ h), TauCeti.tsupport_comp_sub_right]

/-- Around an admissible translation `x`, a closed thickening of the support of `ρ (· - x)`
still lies in `Ω`, so all nearby translations are admissible. -/
private theorem exists_cthickening_tsupport_translateOfMapsTo_subset (ρ : 𝓓(V, ℝ)) {x : E}
    (hx : MapsTo (· + x) (tsupport ρ) Ω) :
    ∃ δ > 0, cthickening δ (tsupport (translateOfMapsTo ρ hx)) ⊆ Ω ∧
      ∀ h : E, ‖h‖ ≤ δ → MapsTo (· + (x + h)) (tsupport ρ) Ω := by
  obtain ⟨δ, hδ, hδΩ⟩ := (translateOfMapsTo ρ hx).hasCompactSupport.isCompact
    |>.exists_cthickening_subset_open Ω.isOpen (translateOfMapsTo ρ hx).tsupport_subset
  refine ⟨δ, hδ, hδΩ, fun h hh z hz => hδΩ ?_⟩
  refine mem_cthickening_of_dist_le _ (z + x) δ _ ?_ ?_
  · rw [tsupport_translateOfMapsTo]
    simpa using hz
  · simpa [dist_eq_norm, ← add_assoc] using hh

/-- The first-order Taylor remainder of the regularization at `x` in the direction `h` is `T`
applied to the first-order Taylor remainder of the translates of `ρ`. -/
private theorem translatePairing_add_sub_sub_eq (T : 𝓓'(Ω, F)) (ρ : 𝓓(V, ℝ)) {x h : E}
    (hx : MapsTo (· + x) (tsupport ρ) Ω) (hxh : MapsTo (· + (x + h)) (tsupport ρ) Ω) :
    T.translatePairing ρ (x + h) - T.translatePairing ρ x - (∂_{h} T).translatePairing ρ x =
      T (translateOfMapsTo ρ hxh - translateOfMapsTo ρ hx + ∂_{h} (translateOfMapsTo ρ hx)) := by
  rw [translatePairing_eq T (translateOfMapsTo_apply ρ hxh),
    translatePairing_eq T (translateOfMapsTo_apply ρ hx),
    translatePairing_eq _ (translateOfMapsTo_apply ρ hx), lineDerivOp_apply_apply]
  simp [sub_eq_add_neg]

/-- The regularization is differentiable at every admissible translation, with derivative given
by the regularizations of the distributional derivatives of `T`. -/
private theorem exists_hasFDerivAt_translatePairing (T : 𝓓'(Ω, F)) (ρ : 𝓓(V, ℝ)) {x : E}
    (hx : MapsTo (· + x) (tsupport ρ) Ω) :
    ∃ L : E →L[ℝ] F, HasFDerivAt (T.translatePairing ρ) L x ∧
      ∀ v, L v = (∂_{v} T).translatePairing ρ x := by
  rcases ρ.hasCompactSupport.eq_zero_or_finiteDimensional ℝ ρ.contDiff.continuous with h | _
  · -- If `ρ = 0` every translate is zero, so the regularization and its derivatives vanish.
    obtain rfl : ρ = 0 := TestFunction.ext (congrFun h)
    exact ⟨0, by rw [translatePairing_zero_kernel]; exact hasFDerivAt_const (0 : F) x,
      fun v => by simp⟩
  let L : E →L[ℝ] F := LinearMap.toContinuousLinearMap
    { toFun := fun v => (∂_{v} T).translatePairing ρ x
      map_add' := fun v w => by simp [lineDerivOp_left_add]
      map_smul' := fun c v => by simp [lineDerivOp_left_smul] }
  refine ⟨L, ?_, fun v => rfl⟩
  -- The translate of `ρ` by `x` and a compact neighbourhood `K` of its support inside `Ω`.
  let φ₀ : 𝓓(Ω, ℝ) := translateOfMapsTo ρ hx
  have hφ₀ : ∀ y, φ₀ y = ρ (y - x) := translateOfMapsTo_apply ρ hx
  obtain ⟨δ, hδ, hδΩ, hδx⟩ := exists_cthickening_tsupport_translateOfMapsTo_subset ρ hx
  let K : Compacts E := (⟨tsupport φ₀, φ₀.hasCompactSupport.isCompact⟩ : Compacts E).cthickening δ
  have hK : (K : Set E) = cthickening δ (tsupport φ₀) := Compacts.coe_cthickening _ _
  obtain ⟨N, C, hC, hT⟩ := T.exists_norm_apply_le (K := K) (hK.trans_subset hδΩ)
  -- For `‖h‖ ≤ δ`, the Taylor remainder of the translates of `ρ`, as a test function on `Ω`.
  let R (h : E) : 𝓓(Ω, ℝ) :=
    if hh : ‖h‖ ≤ δ then translateOfMapsTo ρ (hδx h hh) - φ₀ + ∂_{h} φ₀ else 0
  have hR (h : E) (hh : ‖h‖ ≤ δ) :
      (R h : E → ℝ) = fun y => φ₀ (y - h) - φ₀ y + fderiv ℝ φ₀ y h := by
    ext y
    have hd := φ₀.contDiff.differentiable (by simp) y
    simp [R, hh, hφ₀, translateOfMapsTo_apply, hd.lineDeriv_eq_fderiv, sub_sub, add_comm h x]
  have hδ' : ∀ᶠ h in 𝓝 (0 : E), ‖h‖ ≤ δ := by
    filter_upwards [closedBall_mem_nhds (0 : E) hδ] with h hh using mem_closedBall_zero_iff.1 hh
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (isLittleO_apply_of_norm_iteratedFDeriv_le (R := R) hC hT ?_ fun i _ ε hε => ?_).congr' ?_
    EventuallyEq.rfl
  · filter_upwards [hδ'] with h hh
    rw [hR h hh, hK]
    exact TauCeti.tsupport_sub_sub_add_fderiv_subset _ hh
  · obtain ⟨r, hr, hrem⟩ := φ₀.hasCompactSupport.exists_norm_iteratedFDeriv_sub_sub_add_fderiv_le
      φ₀.contDiff (n := ∞) (i := i) (by exact_mod_cast le_top) hε
    filter_upwards [hδ', ball_mem_nhds (0 : E) hr] with h hh hhr
    rw [hR h hh]
    exact hrem h (mem_ball_zero_iff.1 hhr)
  · filter_upwards [hδ'] with h hh
    rw [show L h = (∂_{h} T).translatePairing ρ x from rfl,
      translatePairing_add_sub_sub_eq T ρ hx (hδx h hh)]
    simp only [R, φ₀, hh, dite_true]

/-- The regularization is differentiable at every admissible translation. -/
theorem differentiableAt_translatePairing (T : 𝓓'(Ω, F)) (ρ : 𝓓(V, ℝ)) {x : E}
    (hx : MapsTo (· + x) (tsupport ρ) Ω) : DifferentiableAt ℝ (T.translatePairing ρ) x :=
  let ⟨_, hL, _⟩ := exists_hasFDerivAt_translatePairing T ρ hx
  hL.differentiableAt

/-- **The derivative of a regularization.** At every admissible translation, the derivative of
`x ↦ T (ρ (· - x))` in the direction `v` is the regularization of the distributional derivative
`∂_{v} T`. -/
theorem fderiv_translatePairing_apply (T : 𝓓'(Ω, F)) (ρ : 𝓓(V, ℝ)) {x : E}
    (hx : MapsTo (· + x) (tsupport ρ) Ω) (v : E) :
    fderiv ℝ (T.translatePairing ρ) x v = (∂_{v} T).translatePairing ρ x := by
  obtain ⟨L, hL, hLv⟩ := exists_hasFDerivAt_translatePairing T ρ hx
  rw [hL.fderiv, hLv]

/-- On admissible translations, regularizing an iterated distributional derivative `∂^{m} T` by `ρ`
moves the derivatives onto `ρ` with sign `(-1)^k`. -/
theorem translatePairing_iteratedLineDerivOp (T : 𝓓'(Ω, F)) (ρ : 𝓓(V, ℝ)) {x : E}
    (hx : MapsTo (· + x) (tsupport ρ) Ω) {k : ℕ} (m : Fin k → E) :
    (∂^{m} T).translatePairing ρ x = (-1 : ℝ) ^ k • T.translatePairing (∂^{m} ρ) x := by
  rw [translatePairing_eq _ (translateOfMapsTo_apply ρ hx), iteratedLineDerivOp_apply_apply,
    TestFunction.iteratedLineDerivOp_comp_rev]
  congr 1
  symm
  refine translatePairing_eq T fun y => ?_
  rw [TestFunction.iteratedLineDerivOp_apply_eq_iteratedFDeriv,
    TestFunction.iteratedLineDerivOp_apply_eq_iteratedFDeriv,
    funext (translateOfMapsTo_apply ρ hx), iteratedFDeriv_comp_sub]

/-- **Iterated directional derivatives of a regularization.** At an admissible translation `x`, the
iterated directional derivative of `T.translatePairing ρ` along `vs` is the regularization of the
iterated distributional derivative `∂^{vs.get} T`. -/
theorem iteratedFDerivAlong_translatePairing (T : 𝓓'(Ω, F)) (ρ : 𝓓(V, ℝ)) {x : E}
    (hx : MapsTo (· + x) (tsupport ρ) Ω) (vs : List E) :
    TauCeti.iteratedFDerivAlong ℝ vs (T.translatePairing ρ) x =
      (∂^{vs.get} T).translatePairing ρ x := by
  have hU := ρ.hasCompactSupport.isCompact.isOpen_setOf_mapsTo_add Ω.isOpen
  induction vs generalizing x with
  | nil => simp
  | cons v vs ih =>
    have hev : TauCeti.iteratedFDerivAlong ℝ vs (T.translatePairing ρ) =ᶠ[𝓝 x]
        (∂^{vs.get} T).translatePairing ρ := by
      filter_upwards [hU.mem_nhds hx] with z hz using ih hz
    have htail : Fin.tail (v :: vs).get = vs.get := by
      ext i
      simp [Fin.tail]
    rw [TauCeti.iteratedFDerivAlong_cons_apply, hev.fderiv_eq,
      fderiv_translatePairing_apply _ ρ hx v, iteratedLineDerivOp_succ_left, htail]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero]

/-- **Iterated directional derivatives of a regularization.** At an admissible translation `x`, the
iterated directional derivative of `T.translatePairing ρ` along `vs` is `T` applied to any test
function on `Ω` agreeing with `y ↦ TauCeti.iteratedFDerivAlong ℝ vs (fun z => ρ (y - z)) x`. -/
theorem iteratedFDerivAlong_translatePairing_eq (T : 𝓓'(Ω, F)) {ρ : 𝓓(V, ℝ)} {x : E}
    (hx : MapsTo (· + x) (tsupport ρ) Ω) (vs : List E) {φ : 𝓓(Ω, ℝ)}
    (hφ : ∀ y, φ y = TauCeti.iteratedFDerivAlong ℝ vs (fun z => ρ (y - z)) x) :
    TauCeti.iteratedFDerivAlong ℝ vs (T.translatePairing ρ) x = T φ := by
  rw [iteratedFDerivAlong_translatePairing T ρ hx vs,
    translatePairing_iteratedLineDerivOp T ρ hx vs.get, ← Pi.smul_apply,
    ← translatePairing_smul_kernel]
  exact translatePairing_eq T fun y =>
    (hφ y).trans <| by
      simpa only [List.ofFn_get] using
        (TestFunction.smul_neg_one_pow_iteratedLineDerivOp_sub_apply ρ vs.get y x).symm

/-- **Regularizations are smooth.** The regularization `x ↦ T (ρ (· - x))` is smooth on the open
set of translations for which `ρ (· - x)` is supported in `Ω`. -/
theorem contDiffOn_translatePairing (T : 𝓓'(Ω, F)) (ρ : 𝓓(V, ℝ)) :
    ContDiffOn ℝ ∞ (T.translatePairing ρ) {x | MapsTo (· + x) (tsupport ρ) Ω} := by
  rcases ρ.hasCompactSupport.eq_zero_or_finiteDimensional ℝ ρ.contDiff.continuous with h | _
  · obtain rfl : ρ = 0 := TestFunction.ext (congrFun h)
    rw [translatePairing_zero_kernel]
    exact contDiffOn_const
  have hU := ρ.hasCompactSupport.isCompact.isOpen_setOf_mapsTo_add Ω.isOpen
  rw [contDiffOn_infty]
  intro n
  induction n generalizing T with
  | zero =>
    exact contDiffOn_zero.2 fun x hx =>
      (differentiableAt_translatePairing T ρ hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (differentiableAt_translatePairing T ρ hx).differentiableWithinAt,
      by simp, ?_⟩
    refine contDiffOn_clm_apply.2 fun v => (ih (∂_{v} T)).congr fun x hx => ?_
    exact fderiv_translatePairing_apply T ρ hx v

/-- **Distributions with vanishing derivatives have locally constant regularizations.** If every
directional derivative of `T` vanishes, then `x ↦ T (ρ (· - x))` is constant on every
preconnected open set of translations for which `ρ (· - x)` is supported in `Ω`. -/
theorem translatePairing_eq_of_lineDerivOp_eq_zero {T : 𝓓'(Ω, F)}
    (hT : ∀ v : E, ∂_{v} T = 0) (ρ : 𝓓(V, ℝ)) {U : Set E} (hUo : IsOpen U)
    (hUc : IsPreconnected U) (hU : ∀ x ∈ U, MapsTo (· + x) (tsupport ρ) Ω) {x y : E}
    (hx : x ∈ U) (hy : y ∈ U) : T.translatePairing ρ x = T.translatePairing ρ y := by
  refine hUo.is_const_of_fderiv_eq_zero hUc
    (fun z hz => (differentiableAt_translatePairing T ρ (hU z hz)).differentiableWithinAt)
    (fun z hz => ?_) hx hy
  ext v
  simp [fderiv_translatePairing_apply T ρ (hU z hz), hT]

variable [FiniteDimensional ℝ E]

section Convolution

open MeasureTheory Function
open ContinuousLinearMap (lsmul)
open scoped Convolution BoundedContinuousFunction Pointwise NNReal

variable (E) in
/-- Indices `(i, j)` of the values of an `i`-th derivative, `i ≤ N`, on the tuple of vectors of
`Module.finBasis ℝ E` indexed by `j`. -/
private abbrev JetIndex (N : ℕ) := Σ i : Fin (N + 1), Fin i → Fin (Module.finrank ℝ E)

/-- The values of a family of multilinear maps of orders at most `N` on tuples of basis
vectors. -/
private noncomputable def basisEvalCLM (N : ℕ) :
    (Π i : Fin (N + 1), E [×i]→L[ℝ] ℝ) →L[ℝ] JetIndex E N → ℝ :=
  ContinuousLinearMap.pi fun k =>
    ContinuousMultilinearMap.apply ℝ _ ℝ (fun l => Module.finBasis ℝ E (k.2 l)) ∘L
      ContinuousLinearMap.proj k.1

/-- A multilinear map is determined by its values on tuples of basis vectors. -/
private theorem basisEvalCLM_injective (N : ℕ) : Injective (basisEvalCLM (E := E) N) :=
  fun _ _ h => funext fun i => ContinuousMultilinearMap.toMultilinearMap_injective <|
    Module.Basis.ext_multilinear (fun _ => Module.finBasis ℝ E) fun v => congrFun h ⟨i, v⟩

/-- On these finite-dimensional families, the norm is controlled by the values on tuples of basis
vectors. -/
private theorem exists_norm_le_mul_norm_basisEvalCLM (N : ℕ) :
    ∃ C : ℝ≥0, ∀ A : Π i : Fin (N + 1), E [×i]→L[ℝ] ℝ, ‖A‖ ≤ C * ‖basisEvalCLM N A‖ := by
  obtain ⟨C, -, hC⟩ := (basisEvalCLM (E := E) N).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (basisEvalCLM_injective N))
  exact ⟨C, ZeroHomClass.bound_of_antilipschitz _ hC⟩

/-- The values on tuples of basis vectors of the derivatives of order at most `N` of a smooth
function supported in `K`, as one bounded continuous real-valued jet. -/
private noncomputable def basisJetCLM (K : Compacts E) (N : ℕ) :
    𝓓_{K}(E, ℝ) →L[ℝ] E →ᵇ (JetIndex E N → ℝ) :=
  (basisEvalCLM N).compLeftContinuousBounded E ∘L
    ∑ i, (ContinuousLinearMap.single ℝ (fun i : Fin (N + 1) => E [×i]→L[ℝ] ℝ) i
      ).compLeftContinuousBounded E ∘L ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i

private theorem basisJetCLM_apply (K : Compacts E) (N : ℕ) (χ : 𝓓_{K}(E, ℝ)) (x : E) :
    basisJetCLM K N χ x = basisEvalCLM N fun i => iteratedFDeriv ℝ i χ x := by
  simp only [basisJetCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compLeftContinuousBounded_apply]
  congr 1
  ext1 i
  simp

private theorem basisJetCLM_apply_apply (K : Compacts E) (N : ℕ) (χ : 𝓓_{K}(E, ℝ)) (x : E)
    (k : JetIndex E N) :
    basisJetCLM K N χ x k = iteratedFDeriv ℝ k.1 χ x (fun l => Module.finBasis ℝ E (k.2 l)) := by
  rw [basisJetCLM_apply]
  rfl

/-- The derivatives of order at most `N` of a smooth function supported in `K` are bounded by the
norm of its jet. -/
private theorem exists_norm_iteratedFDeriv_le_mul_norm_basisJetCLM (K : Compacts E) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ (χ : 𝓓_{K}(E, ℝ)), ∀ i ≤ N, ∀ x,
      ‖iteratedFDeriv ℝ i χ x‖ ≤ C * ‖basisJetCLM K N χ‖ := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_norm_basisEvalCLM (E := E) N
  refine ⟨C, fun χ i hi x => ?_⟩
  calc ‖iteratedFDeriv ℝ i χ x‖
      ≤ ‖fun i : Fin (N + 1) => iteratedFDeriv ℝ i χ x‖ :=
        norm_le_pi_norm (fun i : Fin (N + 1) => iteratedFDeriv ℝ i χ x) ⟨i, Nat.lt_succ_of_le hi⟩
    _ ≤ C * ‖basisJetCLM K N χ x‖ := by rw [basisJetCLM_apply]; exact hC _
    _ ≤ C * ‖basisJetCLM K N χ‖ := by gcongr; exact (basisJetCLM K N χ).norm_coe_le_norm x

/-- The translates of the jet of a smooth function supported in `K` depend continuously on the
translation. -/
private theorem continuous_basisJetCLM_compContinuous (K : Compacts E) (N : ℕ)
    (χ : 𝓓_{K}(E, ℝ)) :
    Continuous fun y : E =>
      (basisJetCLM K N χ).compContinuous ⟨(· - y), continuous_sub_right y⟩ := by
  have hc : HasCompactSupport (basisJetCLM K N χ) := by
    refine HasCompactSupport.intro K.isCompact fun x hx => ?_
    have h0 (i : Fin (N + 1)) : iteratedFDeriv ℝ i χ x = 0 :=
      notMem_support.1 fun h => hx (χ.tsupport_subset (support_iteratedFDeriv_subset _ h))
    rw [basisJetCLM_apply, show (fun i : Fin (N + 1) => iteratedFDeriv ℝ i χ x) = 0 from
      funext h0, map_zero]
  refine Metric.continuous_iff.2 fun y ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.1
    (hc.uniformContinuous_of_continuous (basisJetCLM K N χ).continuous) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun y' hy' => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  refine (BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun x => ?_
  exact (hδε (show dist (x - y') (x - y) < δ by rwa [dist_sub_left])).le

/-- On tests supported in a compact `K ⊆ Ω`, a distribution is bounded by a constant multiple of
the norm of a jet of finite order. -/
private theorem exists_norm_apply_le_mul_norm_basisJetCLM (T : 𝓓'(Ω, F)) {K : Compacts E}
    (hKΩ : (K : Set E) ⊆ Ω) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ χ : 𝓓_{K}(E, ℝ), ‖T (ofSupportedInCLM ℝ hKΩ χ)‖ ≤ C * ‖basisJetCLM K N χ‖ := by
  obtain ⟨N, C, hC0, hC⟩ := T.exists_norm_apply_le hKΩ
  obtain ⟨C₀, hC₀⟩ := exists_norm_iteratedFDeriv_le_mul_norm_basisJetCLM K N
  refine ⟨N, C * C₀, by positivity, fun χ => ?_⟩
  rw [mul_assoc]
  exact hC _ (by simpa using χ.tsupport_subset) _ (by positivity) fun i hi x => by
    simpa using hC₀ χ i hi x

/-- A scalar functional of a distribution, restricted to tests supported in `K` and bounded by
the norm of their jets, is the composition of the jet with a continuous functional on the space of
jets (Hahn–Banach). -/
private theorem exists_continuousLinearMap_comp_basisJetCLM_eq (T : 𝓓'(Ω, F)) {K : Compacts E}
    (hKΩ : (K : Set E) ⊆ Ω) {N : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hbound : ∀ χ : 𝓓_{K}(E, ℝ), ‖T (ofSupportedInCLM ℝ hKΩ χ)‖ ≤ C * ‖basisJetCLM K N χ‖)
    (ℓ : F →L[ℝ] ℝ) :
    ∃ g : (E →ᵇ (JetIndex E N → ℝ)) →L[ℝ] ℝ,
      ∀ χ : 𝓓_{K}(E, ℝ), g (basisJetCLM K N χ) = ℓ (T (ofSupportedInCLM ℝ hKΩ χ)) := by
  have hinj : Injective (basisJetCLM K N) := fun χ χ' h => by
    refine ContDiffMapSupportedIn.structureMapCLM_zero_injective ℝ (n := ⊤) ?_
    ext1 x
    have hx : (fun i : Fin (N + 1) => iteratedFDeriv ℝ i χ x) =
        fun i : Fin (N + 1) => iteratedFDeriv ℝ i χ' x :=
      basisEvalCLM_injective N (by rw [← basisJetCLM_apply K N χ x, ← basisJetCLM_apply, h])
    simpa [ContDiffMapSupportedIn.structureMapCLM_top_apply] using congrFun hx ⟨0, N.succ_pos⟩
  let e := LinearEquiv.ofInjective (basisJetCLM K N).toLinearMap hinj
  let g₁ : LinearMap.range (basisJetCLM K N).toLinearMap →ₗ[ℝ] ℝ :=
    (ℓ ∘L (T : 𝓓(Ω, ℝ) →L[ℝ] F) ∘L ofSupportedInCLM ℝ hKΩ).toLinearMap ∘ₗ e.symm.toLinearMap
  -- `g₁` is by definition `ℓ ∘ T` read through the inverse of `e`.
  have hg₁ (χ : 𝓓_{K}(E, ℝ)) : g₁ (e χ) = ℓ (T (ofSupportedInCLM ℝ hKΩ χ)) :=
    congrArg (fun χ => ℓ (T (ofSupportedInCLM ℝ hKΩ χ))) (e.symm_apply_apply χ)
  have hc : 0 ≤ ‖ℓ‖ * C := by positivity
  obtain ⟨g, hg, -⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm _ g₁
    (p := (‖ℓ‖ * C).toNNReal • normSeminorm ℝ _)
    (continuous_norm.const_smul _) fun w => by
      obtain ⟨χ, rfl⟩ := e.surjective w
      rw [hg₁, smul_apply, coe_normSeminorm, LinearEquiv.ofInjective_apply, NNReal.smul_def,
        Real.coe_toNNReal _ hc, smul_eq_mul, mul_assoc]
      exact (ℓ.le_opNorm _).trans (by gcongr; exact hbound χ)
  exact ⟨g, fun χ => by
    rw [← hg₁, ← hg, LinearEquiv.ofInjective_apply, ContinuousLinearMap.coe_coe]⟩

variable [CompleteSpace F] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ]
  [μ.IsAddLeftInvariant]

omit [SFinite μ] [μ.IsAddLeftInvariant] in
/-- The translates of a test function `ρ` have a jet which is a bounded continuous path in the
space of jets, integrable against any integrable `f`. -/
private theorem exists_translate_jet_path (ρ : 𝓓(V, ℝ)) {f : E → ℝ} (hf : Integrable f μ)
    (N : ℕ) :
    ∃ Θ : E → E →ᵇ (JetIndex E N → ℝ),
      (∀ y x k, Θ y x k =
        iteratedFDeriv ℝ k.1 ρ (x - y) (fun l => Module.finBasis ℝ E (k.2 l))) ∧
      Integrable (fun y => f y • Θ y) μ := by
  let Kρ : Compacts E := ⟨tsupport ρ, ρ.hasCompactSupport.isCompact⟩
  let ρK : 𝓓_{Kρ}(E, ℝ) := .of_support_subset ρ.contDiff (subset_tsupport _)
  have hρK : ⇑ρK = ρ := funext <| ContDiffMapSupportedIn.coe_of_support_subset _ _
  let Θ (y : E) : E →ᵇ (JetIndex E N → ℝ) :=
    (basisJetCLM Kρ N ρK).compContinuous ⟨(· - y), continuous_sub_right y⟩
  have hΘb (y : E) : ‖Θ y‖ ≤ ‖basisJetCLM Kρ N ρK‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x =>
      (basisJetCLM Kρ N ρK).norm_coe_le_norm (x - y)
  refine ⟨Θ, fun y x k => by simp [Θ, basisJetCLM_apply_apply, hρK], ?_⟩
  exact hf.smul_bdd _ (continuous_basisJetCLM_compContinuous Kρ N ρK).aestronglyMeasurable
    (ae_of_all _ hΘb)

omit [CompleteSpace F] [MeasurableSpace E] [BorelSpace E] in
/-- The translate of `ρ` by a point of `tsupport f` is a test supported in `K` whose jet is the
corresponding point of the path of jets. -/
private theorem exists_basisJetCLM_eq_translate (T : 𝓓'(Ω, F)) (ρ : 𝓓(V, ℝ)) {f : E → ℝ}
    {K : Compacts E} (hKΩ : (K : Set E) ⊆ Ω) (hK : tsupport f + tsupport ρ ⊆ K) {N : ℕ}
    {Θ : E → E →ᵇ (JetIndex E N → ℝ)}
    (hΘ : ∀ y x k, Θ y x k =
      iteratedFDeriv ℝ k.1 ρ (x - y) (fun l => Module.finBasis ℝ E (k.2 l)))
    {y : E} (hy : y ∈ tsupport f) : ∃ χ : 𝓓_{K}(E, ℝ),
      basisJetCLM K N χ = Θ y ∧ T (ofSupportedInCLM ℝ hKΩ χ) = T.translatePairing ρ y := by
  have hs : support (fun x => ρ (x - y)) ⊆ K := fun x hx =>
    hK ⟨y, hy, x - y, subset_tsupport _ hx, add_sub_cancel y x⟩
  let χ : 𝓓_{K}(E, ℝ) := .of_support_subset (ρ.contDiff.comp (contDiff_id.sub contDiff_const)) hs
  have hχ : ⇑χ = fun x => ρ (x - y) := funext <| ContDiffMapSupportedIn.coe_of_support_subset _ _
  refine ⟨χ, ?_, (translatePairing_eq T fun x => by simp [hχ]).symm⟩
  ext x k : 2
  rw [basisJetCLM_apply_apply, hΘ, hχ, iteratedFDeriv_comp_sub]

/-- The path of jets of the translates of `ρ` integrates, against `f`, to the jet of `f ⋆ ρ`. -/
private theorem integral_smul_eq_basisJetCLM (ρ : 𝓓(V, ℝ)) {f : E → ℝ} (hf : Integrable f μ)
    {K : Compacts E} {N : ℕ} {Θ : E → E →ᵇ (JetIndex E N → ℝ)}
    (hΘ : ∀ y x k, Θ y x k =
      iteratedFDeriv ℝ k.1 ρ (x - y) (fun l => Module.finBasis ℝ E (k.2 l)))
    (hfΘ : Integrable (fun y => f y • Θ y) μ) {ψK : 𝓓_{K}(E, ℝ)}
    (hψ : ⇑ψK = f ⋆[lsmul ℝ ℝ, μ] ρ) : ∫ y, f y • Θ y ∂μ = basisJetCLM K N ψK := by
  ext x k : 2
  have hL := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k).comp
    (BoundedContinuousFunction.evalCLM ℝ x)).integral_comp_comm hfΘ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    BoundedContinuousFunction.evalCLM_apply] at hL
  have hconv := (ρ.hasCompactSupport.iteratedFDeriv k.1).convolutionExists_right
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k.1 => E) ℝ ℝ).comp
      (lsmul ℝ ℝ)) hf.locallyIntegrable (ρ.contDiff.continuous_iteratedFDeriv (by simp)) x
  rw [← hL, basisJetCLM_apply_apply, hψ,
    ρ.hasCompactSupport.iteratedFDeriv_convolution_right _ hf.locallyIntegrable ρ.contDiff
      (by exact_mod_cast le_top), convolution_def,
    ContinuousMultilinearMap.integral_apply hconv]
  congr 1
  ext y
  simp [hΘ]

omit [CompleteSpace F] [SFinite μ] [μ.IsAddLeftInvariant] in
/-- The regularization of a distribution against an integrable compactly supported `f` is
integrable, when the translates of `ρ` by the points of `tsupport f` are supported in `Ω`. -/
private theorem integrable_smul_translatePairing (T : 𝓓'(Ω, F)) (ρ : 𝓓(V, ℝ)) {f : E → ℝ}
    (hf : Integrable f μ) (hfc : HasCompactSupport f)
    (hfρ : ∀ y ∈ tsupport f, MapsTo (· + y) (tsupport ρ) Ω) :
    Integrable (fun y => f y • T.translatePairing ρ y) μ := by
  have hcont : ContinuousOn (T.translatePairing ρ) (tsupport f) :=
    (T.contDiffOn_translatePairing ρ).continuousOn.mono hfρ
  refine (hf.integrableOn.smul_continuousOn hcont hfc.isCompact
    ).integrable_of_forall_notMem_eq_zero fun y hy => ?_
  simp [image_eq_zero_of_notMem_tsupport hy]

/-- **A distribution passes under a convolution integral.** Let `ψ` be a test function which is
the convolution `f ⋆ ρ`, `ψ x = ∫ f y * ρ (x - y) ∂μ(y)`, of an integrable compactly supported
`f` with a test function `ρ` whose translates by the points of `tsupport f` are supported in `Ω`.
Then `T ψ` is the integral of the regularization against `f`:

`T ψ = ∫ f y • T (ρ (· - y)) ∂μ(y)`.

Pairing the regularization of `T` with a test function is therefore pairing `T` with a
convolution, which is how regularizations recover a distribution as the kernel shrinks. -/
theorem apply_eq_integral_smul_translatePairing (T : 𝓓'(Ω, F)) (ρ : 𝓓(V, ℝ)) {f : E → ℝ}
    (hf : Integrable f μ) (hfc : HasCompactSupport f)
    (hfρ : ∀ y ∈ tsupport f, MapsTo (· + y) (tsupport ρ) Ω) {ψ : 𝓓(Ω, ℝ)}
    (hψ : ⇑ψ = f ⋆[lsmul ℝ ℝ, μ] ρ) :
    T ψ = ∫ y, f y • T.translatePairing ρ y ∂μ := by
  classical
  -- Strategy: on tests supported in a compact `K`, `T` is bounded by the sup norm of a jet of
  -- finite order, valued in a Banach space. After applying a functional `ℓ` on `F`, Hahn–Banach
  -- extends `ℓ ∘ T` to a continuous functional `g` on that space, and `g` commutes with the
  -- Bochner integral of the jets of the translates of `ρ`, which is the jet of `ψ`.
  -- The translates of `ρ` and the test function `ψ` are supported in one compact `K ⊆ Ω`.
  let K : Compacts E :=
    ⟨tsupport f + tsupport ρ, hfc.isCompact.add ρ.hasCompactSupport.isCompact⟩
  have hKΩ : (K : Set E) ⊆ Ω := by
    rintro _ ⟨y, hy, z, hz, rfl⟩
    simpa [add_comm] using hfρ y hy hz
  obtain ⟨N, C, hC0, hbound⟩ := exists_norm_apply_le_mul_norm_basisJetCLM T hKΩ
  obtain ⟨Θ, hΘ, hfΘ⟩ := exists_translate_jet_path ρ hf N
  -- The test function `ψ` is supported in `K`, and the path integrates to its jet.
  have hψK : support ψ ⊆ K := by
    rw [hψ]
    exact (support_convolution_subset _).trans
      (add_subset_add (subset_tsupport _) (subset_tsupport _))
  let ψK : 𝓓_{K}(E, ℝ) := .of_support_subset ψ.contDiff hψK
  have hψK' : ⇑ψK = ψ := funext <| ContDiffMapSupportedIn.coe_of_support_subset _ _
  have hψψK : ofSupportedInCLM ℝ hKΩ ψK = ψ := by
    ext x
    simp [hψK']
  have hint := integral_smul_eq_basisJetCLM ρ hf hΘ hfΘ (ψK := ψK) (hψK'.trans hψ)
  -- Scalarize, and extend the bounded functional `T` from the jets of tests by Hahn–Banach.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ => ?_
  rw [← ContinuousLinearMap.integral_comp_comm ℓ
    (integrable_smul_translatePairing T ρ hf hfc hfρ)]
  obtain ⟨g, hgjet⟩ := exists_continuousLinearMap_comp_basisJetCLM_eq T hKΩ hC0 hbound ℓ
  have hpt (y : E) : g (f y • Θ y) = ℓ (f y • T.translatePairing ρ y) := by
    by_cases hy : y ∈ tsupport f
    · obtain ⟨χ, hχ, hTχ⟩ := exists_basisJetCLM_eq_translate T ρ hKΩ
        (K := K) subset_rfl hΘ hy
      rw [map_smul, map_smul, ← hχ, hgjet, hTχ]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  calc ℓ (T ψ) = g (∫ y, f y • Θ y ∂μ) := by rw [hint, hgjet, hψψK]
    _ = ∫ y, ℓ (f y • T.translatePairing ρ y) ∂μ := by
      rw [← g.integral_comp_comm hfΘ]
      exact integral_congr_ae (ae_of_all _ hpt)

end Convolution

section ParametricIntegral

open MeasureTheory Function
open scoped BoundedContinuousFunction

variable [CompleteSpace F] {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

/-- A family of smooth functions supported in `K` with jointly continuous derivatives has an
integrable path of jets, which integrates to the jet of the integral of the family. -/
private theorem integral_basisJetCLM_eq {K : Compacts E} (N : ℕ) {f : Y → 𝓓_{K}(E, ℝ)}
    (hf : ∀ k : ℕ, Continuous fun p : Y × E ↦ iteratedFDeriv ℝ k (f p.1) p.2)
    {ψ : 𝓓_{K}(E, ℝ)} (hψ : ∀ x, ψ x = ∫ y, f y x ∂μ) :
    Integrable (fun y ↦ basisJetCLM K N (f y)) μ ∧
      ∫ y, basisJetCLM K N (f y) ∂μ = basisJetCLM K N ψ := by
  have hfc : Continuous f :=
    ContDiffMapSupportedIn.continuous_of_continuous_iteratedFDeriv fun k _ ↦ hf k
  have hΘi : Integrable (fun y ↦ basisJetCLM K N (f y)) μ :=
    ((basisJetCLM K N).continuous.comp hfc).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨hΘi, ?_⟩
  -- The jets of `ψ` are the integrals of the jets of the `f y`.
  have hderiv (k : ℕ) (x : E) :
      iteratedFDeriv ℝ k ψ x = ∫ y, iteratedFDeriv ℝ k (f y) x ∂μ := by
    rw [show (ψ : E → ℝ) = fun z ↦ ∫ y, f y z ∂μ from funext hψ]
    exact TauCeti.iteratedFDeriv_integral_of_continuous_jets isOpen_univ
      (fun y ↦ (f y).contDiff.contDiffOn) (fun k ↦ (hf k).continuousOn) k (mem_univ x)
  ext x k : 2
  have hL := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k).comp
    (BoundedContinuousFunction.evalCLM ℝ x)).integral_comp_comm hΘi
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    BoundedContinuousFunction.evalCLM_apply] at hL
  have hki : Integrable (fun y ↦ iteratedFDeriv ℝ k.1 (f y) x) μ :=
    ((hf k.1).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [← hL, basisJetCLM_apply_apply, hderiv, ContinuousMultilinearMap.integral_apply hki]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [basisJetCLM_apply_apply])

/-- **A distribution passes under a compact-parameter integral.** Let `f y`, for `y` in a compact
space `Y`, be test functions supported in a fixed compact `K ⊆ Ω` whose derivatives of every
order are jointly continuous in `y` and the point. If the test function `ψ` is the integral
`ψ x = ∫ f y x ∂μ` against a finite measure `μ`, then

`T ψ = ∫ T (f y) ∂μ`. -/
theorem apply_eq_integral_of_continuous_iteratedFDeriv (T : 𝓓'(Ω, F)) {K : Compacts E}
    (hKΩ : (K : Set E) ⊆ Ω) {f : Y → 𝓓(Ω, ℝ)} (hfK : ∀ y, tsupport (f y) ⊆ K)
    (hf : ∀ k : ℕ, Continuous fun p : Y × E ↦ iteratedFDeriv ℝ k (f p.1) p.2)
    {ψ : 𝓓(Ω, ℝ)} (hψ : ∀ x, ψ x = ∫ y, f y x ∂μ) :
    T ψ = ∫ y, T (f y) ∂μ := by
  classical
  -- As in `apply_eq_integral_smul_translatePairing`: the jets of the `f y` form a path in a
  -- Banach space of jets, integrating to the jet of `ψ`, and Hahn–Banach extends each scalar
  -- functional of `T` to that space.
  obtain ⟨N, C, hC0, hbound⟩ := exists_norm_apply_le_mul_norm_basisJetCLM T hKΩ
  have hsK (y : Y) : support (f y) ⊆ K := (subset_tsupport _).trans (hfK y)
  let fK : Y → 𝓓_{K}(E, ℝ) := fun y ↦ .of_support_subset (f y).contDiff (hsK y)
  have hfK' (y : Y) : ⇑(fK y) = f y := funext <| ContDiffMapSupportedIn.coe_of_support_subset _ _
  have hfKΩ (y : Y) : ofSupportedInCLM ℝ hKΩ (fK y) = f y := by
    ext x
    simp [hfK']
  -- The test function `ψ` is supported in `K`.
  have hψK : support ψ ⊆ K := fun x hx ↦ by
    by_contra hxK
    refine hx ?_
    rw [hψ]
    exact integral_eq_zero_of_ae (ae_of_all _ fun y ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hxK (hfK y h))
  let ψK : 𝓓_{K}(E, ℝ) := .of_support_subset ψ.contDiff hψK
  have hψK' : ⇑ψK = ψ := funext <| ContDiffMapSupportedIn.coe_of_support_subset _ _
  have hψψK : ofSupportedInCLM ℝ hKΩ ψK = ψ := by
    ext x
    simp [hψK']
  obtain ⟨hΘi, hint⟩ := integral_basisJetCLM_eq (μ := μ) N (f := fK)
    (fun k ↦ by simpa only [hfK'] using hf k) (ψ := ψK) fun x ↦ by simp [hψK', hfK', hψ]
  have hTi : Integrable (fun y ↦ T (f y)) μ :=
    (T.continuous.comp (TestFunction.continuous_of_continuous_iteratedFDeriv K.isCompact hKΩ hfK
      fun k _ ↦ hf k)).integrable_of_hasCompactSupport (.of_compactSpace _)
  -- Scalarize, and extend the bounded functional `T` from the jets of tests by Hahn–Banach.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ => ?_
  rw [← ContinuousLinearMap.integral_comp_comm ℓ hTi]
  obtain ⟨g, hgjet⟩ := exists_continuousLinearMap_comp_basisJetCLM_eq T hKΩ hC0 hbound ℓ
  calc ℓ (T ψ) = g (∫ y, basisJetCLM K N (fK y) ∂μ) := by rw [hint, hgjet, hψψK]
    _ = ∫ y, ℓ (T (f y)) ∂μ := by
      rw [← g.integral_comp_comm hΘi]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [hgjet, hfKΩ])

/-- **The complex-linear extension passes under a compact-parameter integral.** Let `f y`, for `y`
in a compact space `Y`, be complex test functions supported in a fixed compact `K ⊆ Ω` whose
derivatives of every order are jointly continuous in `y` and the point. If the test function `ψ`
is the integral `ψ x = ∫ f y x ∂μ` against a finite measure `μ`, then

`T ψ = ∫ T (f y) ∂μ`. -/
theorem complexPairing_eq_integral_of_continuous_iteratedFDeriv (T : 𝓓'(Ω, ℂ))
    {K : Compacts E} (hKΩ : (K : Set E) ⊆ Ω) {f : Y → 𝓓(Ω, ℂ)} (hfK : ∀ y, tsupport (f y) ⊆ K)
    (hf : ∀ k : ℕ, Continuous fun p : Y × E ↦ iteratedFDeriv ℝ k (f p.1) p.2)
    {ψ : 𝓓(Ω, ℂ)} (hψ : ∀ x, ψ x = ∫ y, f y x ∂μ) :
    T.complexPairing ψ = ∫ y, T.complexPairing (f y) ∂μ := by
  -- The real and imaginary parts of the `f y` satisfy the same hypotheses.
  have hpart (L : ℂ →L[ℝ] ℝ) : T (postcompCLM (𝕜 := ℝ) L ψ) =
      ∫ y, T (postcompCLM (𝕜 := ℝ) L (f y)) ∂μ := by
    refine T.apply_eq_integral_of_continuous_iteratedFDeriv hKΩ
      (f := fun y ↦ postcompCLM (𝕜 := ℝ) L (f y)) (fun y ↦ ?_) (fun k ↦ ?_) (fun x ↦ ?_)
    · rw [postcompCLM_apply]
      exact (tsupport_comp_subset (map_zero L) _).trans (hfK y)
    · have h (p : Y × E) : iteratedFDeriv ℝ k (postcompCLM (𝕜 := ℝ) L (f p.1)) p.2 =
          L.compContinuousMultilinearMap (iteratedFDeriv ℝ k (f p.1) p.2) := by
        rw [postcompCLM_apply]
        exact L.iteratedFDeriv_comp_left (f p.1).contDiff.contDiffAt (mod_cast le_top)
      simp only [h]
      exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E) ℂ ℝ
        L).continuous.comp (hf k)
    · have hc : Continuous fun y ↦ f y x := by
        have h0 := (hf 0).comp (continuous_id.prodMk (continuous_const (y := x)))
        simpa only [Function.comp_def, id_eq, iteratedFDeriv_zero_apply] using
          (continuous_eval_const (fun _ : Fin 0 ↦ (0 : E))).comp h0
      rw [postcompCLM_apply, Function.comp_apply, hψ, ← L.integral_comp_comm
        (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
      simp only [postcompCLM_apply, Function.comp_apply]
  have hint (L : ℂ →L[ℝ] ℝ) : Integrable (fun y ↦ T (postcompCLM (𝕜 := ℝ) L (f y))) μ :=
    (T.continuous.comp ((postcompCLM (𝕜 := ℝ) L).continuous.comp
      (TestFunction.continuous_of_continuous_iteratedFDeriv K.isCompact hKΩ hfK fun k _ ↦ hf k)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [complexPairing_apply, hpart, hpart, ← integral_const_mul,
    ← integral_add (hint _) ((hint _).const_mul Complex.I)]
  simp only [complexPairing_apply]

open scoped Pointwise in
/-- **A distribution passes under an integral of translates.** Let `Ψ` be a continuous compactly
supported function on `X` and `Φ : X → E` continuous on its support, such that the translates
`ρ (· - Φ x)` of a test function `ρ` are supported in `Ω` for `x` in the support of `Ψ`. If the test
function `ψ` is `ψ w = ∫ Ψ x ρ (w - Φ x) dν(x)`, then `T ψ` is the integral of the regularization
`x ↦ T (ρ (· - x))` along `Φ` against `Ψ`:

`T ψ = ∫ Ψ x • T (ρ (· - Φ x)) dν(x)`.

With `Φ = id` and a continuous `Ψ` this is the identity of
`Distribution.apply_eq_integral_smul_translatePairing`. -/
theorem apply_eq_integral_smul_translatePairing_comp (T : 𝓓'(Ω, F)) (ρ : 𝓓(V, ℝ)) {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasureOnCompacts ν] {Ψ : X → ℝ} (hΨ : Continuous Ψ) (hΨc : HasCompactSupport Ψ)
    {Φ : X → E} (hΦ : ContinuousOn Φ (tsupport Ψ))
    (hΦρ : ∀ x ∈ tsupport Ψ, MapsTo (· + Φ x) (tsupport ρ) Ω) {ψ : 𝓓(Ω, ℝ)}
    (hψ : ∀ w, ψ w = ∫ x, Ψ x * ρ (w - Φ x) ∂ν) :
    T ψ = ∫ x, Ψ x • T.translatePairing ρ (Φ x) ∂ν := by
  classical
  -- Integrate over the compact support `C` of `Ψ`, a compact space with a finite measure.
  set C := tsupport Ψ
  have hC : IsCompact C := hΨc.isCompact
  have hCm : MeasurableSet C := (isClosed_tsupport Ψ).measurableSet
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  set νC : Measure C := ν.comap Subtype.val
  have : IsFiniteMeasure νC := ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective (fun s hs ↦ hCm.subtype_image hs) _
      MeasurableSet.univ, image_univ, Subtype.range_coe]
    exact hC.measure_lt_top⟩
  have hΦc : Continuous fun y : C ↦ Φ y := continuousOn_iff_continuous_domRestrict.1 hΦ
  let f : C → 𝓓(Ω, ℝ) := fun y ↦ Ψ y • translateOfMapsTo ρ (hΦρ y y.property)
  have hf_apply (y : C) (w : E) : f y w = Ψ y * ρ (w - Φ y) := by
    simp [f, translateOfMapsTo_apply]
  -- The translates are supported in the common compact set `Φ '' C + supp ρ ⊆ Ω`.
  let K : Compacts E :=
    ⟨Φ '' C + tsupport ρ, (hC.image_of_continuousOn hΦ).add ρ.hasCompactSupport.isCompact⟩
  have hKΩ : (K : Set E) ⊆ Ω := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, b, hb, rfl⟩
    simpa [add_comm] using hΦρ y hy hb
  have hfK (y : C) : tsupport (f y) ⊆ K := by
    intro w hw
    have hsub : tsupport (f y) ⊆ tsupport (translateOfMapsTo ρ (hΦρ y y.property)) :=
      tsupport_smul_subset_right (fun _ : E ↦ Ψ y) (translateOfMapsTo ρ (hΦρ y y.property))
    have hw' : w - Φ y ∈ tsupport ρ := by
      simpa [tsupport_translateOfMapsTo] using hsub hw
    exact ⟨Φ y, ⟨y, y.property, rfl⟩, w - Φ y, hw', add_sub_cancel _ _⟩
  have hf (k : ℕ) : Continuous fun p : C × E ↦ iteratedFDeriv ℝ k (f p.1) p.2 := by
    have h (p : C × E) : iteratedFDeriv ℝ k (f p.1) p.2 =
        Ψ p.1 • iteratedFDeriv ℝ k ρ (p.2 - Φ p.1) := by
      have hfun : (f p.1 : E → ℝ) = Ψ p.1 • fun w ↦ ρ (w - Φ p.1) := by
        ext w
        simp [hf_apply]
      rw [hfun, iteratedFDeriv_const_smul_apply (f := fun w ↦ ρ (w - Φ p.1))
        ((ρ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le (by simp)),
        iteratedFDeriv_comp_sub]
    simp only [h]
    exact (hΨ.comp (continuous_subtypeVal.comp continuous_fst)).smul
      ((ρ.contDiff.continuous_iteratedFDeriv (by simp)).comp
        (continuous_snd.sub (hΦc.comp continuous_fst)))
  -- Integrals over the subtype `C` with respect to `νC` are integrals over `X` of functions
  -- vanishing off `C` (`MeasureTheory.integral_eq_subtype_comap_of_ae_eq_zero`).
  have hΨ0 (x : X) (hx : x ∈ Cᶜ) : Ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hint := T.apply_eq_integral_of_continuous_iteratedFDeriv hKΩ hfK hf (μ := νC) (ψ := ψ)
    fun w ↦ by
      simpa only [hf_apply, smul_eq_mul] using (hψ w).trans
        (integral_eq_subtype_comap_of_ae_eq_zero hCm
          (ae_restrict_of_forall_mem hCm.compl fun x hx ↦ by simp [hΨ0 x hx]))
  refine hint.trans (Eq.trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    (integral_eq_subtype_comap_of_ae_eq_zero hCm
      (ae_restrict_of_forall_mem hCm.compl fun x hx ↦ by simp [hΨ0 x hx])).symm)
  simp only [f, map_smul]
  rw [translatePairing_eq T (translateOfMapsTo_apply ρ (hΦρ y y.property))]

end ParametricIntegral

end Distribution

namespace ContinuousLinearMap

open MeasureTheory Function TestFunction

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {Ω : Opens E}
  {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

/-- **A continuous linear map on vector-valued tests passes under a compact-parameter integral.**
Let `f y`, for `y` in a compact space `Y`, be test functions with values in a finite-dimensional
space `F`, supported in a fixed compact `K ⊆ Ω`, whose derivatives of every order are jointly
continuous in `y` and the point. If the test function `ψ` is the integral `ψ x = ∫ f y x ∂μ`
against a finite measure `μ`, then `T ψ = ∫ T (f y) ∂μ`. With alternating forms as values, this
applies to currents. -/
theorem apply_eq_integral_of_continuous_iteratedFDeriv (T : 𝓓(Ω, F) →L[ℝ] V)
    {K : Compacts E} (hKΩ : (K : Set E) ⊆ Ω) {f : Y → 𝓓(Ω, F)} (hfK : ∀ y, tsupport (f y) ⊆ K)
    (hf : ∀ k : ℕ, Continuous fun p : Y × E ↦ iteratedFDeriv ℝ k (f p.1) p.2)
    {ψ : 𝓓(Ω, F)} (hψ : ∀ x, ψ x = ∫ y, f y x ∂μ) :
    T ψ = ∫ y, T (f y) ∂μ := by
  classical
  -- Expand every test function in the coordinates of a basis `b` of `F`, and apply the scalar
  -- statement to the scalar distributions `φ ↦ T (φ • b j)`.
  let b := Module.finBasis ℝ F
  let c (j : Fin (Module.finrank ℝ F)) : F →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord j)
  let e (j : Fin (Module.finrank ℝ F)) : ℝ →L[ℝ] F := toSpanSingleton ℝ (b j)
  have hsum (φ : 𝓓(Ω, F)) :
      T φ = ∑ j, (T ∘L postcompCLM (𝕜 := ℝ) (e j)) (postcompCLM (𝕜 := ℝ) (c j) φ) := by
    simp only [coe_comp, Function.comp_apply, ← map_sum]
    congr 1
    ext x
    simp only [postcompCLM_apply, FunLike.coe_sum, Finset.sum_apply,
      LinearMap.coe_toContinuousLinearMap', c, e]
    exact (b.sum_repr (φ x)).symm
  have hcont : Continuous f := TestFunction.continuous_of_continuous_iteratedFDeriv K.isCompact
    hKΩ hfK fun k _ ↦ hf k
  have hint (j : Fin (Module.finrank ℝ F)) : Integrable (fun y ↦
      (T ∘L postcompCLM (𝕜 := ℝ) (e j)) (postcompCLM (𝕜 := ℝ) (c j) (f y))) μ :=
    ((T ∘L postcompCLM (𝕜 := ℝ) (e j)).continuous.comp
      ((postcompCLM (𝕜 := ℝ) (c j)).continuous.comp hcont)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj (j : Fin (Module.finrank ℝ F)) :
      (T ∘L postcompCLM (𝕜 := ℝ) (e j)) (postcompCLM (𝕜 := ℝ) (c j) ψ) =
        ∫ y, (T ∘L postcompCLM (𝕜 := ℝ) (e j)) (postcompCLM (𝕜 := ℝ) (c j) (f y)) ∂μ := by
    refine Distribution.apply_eq_integral_of_continuous_iteratedFDeriv
      (T ∘L postcompCLM (𝕜 := ℝ) (e j) : 𝓓'(Ω, V)) hKΩ
      (f := fun y ↦ postcompCLM (𝕜 := ℝ) (c j) (f y)) (fun y ↦ ?_) (fun k ↦ ?_) (fun x ↦ ?_)
    · rw [postcompCLM_apply]
      exact (tsupport_comp_subset (map_zero _) _).trans (hfK y)
    · have h (p : Y × E) : iteratedFDeriv ℝ k (postcompCLM (𝕜 := ℝ) (c j) (f p.1)) p.2 =
          (c j).compContinuousMultilinearMap (iteratedFDeriv ℝ k (f p.1) p.2) := by
        rw [postcompCLM_apply]
        exact (c j).iteratedFDeriv_comp_left (f p.1).contDiff.contDiffAt (mod_cast le_top)
      simp only [h]
      exact (compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E) F ℝ (c j)).continuous.comp
        (hf k)
    · have hc : Continuous fun y ↦ f y x := by
        have h0 := (hf 0).comp (continuous_id.prodMk (continuous_const (y := x)))
        simpa only [Function.comp_def, id_eq, iteratedFDeriv_zero_apply] using
          (continuous_eval_const (fun _ : Fin 0 ↦ (0 : E))).comp h0
      rw [postcompCLM_apply, Function.comp_apply, hψ,
        ← (c j).integral_comp_comm (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
      simp only [postcompCLM_apply, Function.comp_apply]
  rw [hsum, Finset.sum_congr rfl fun j _ ↦ hj j, ← integral_finsetSum _ fun j _ ↦ hint j]
  exact integral_congr_ae (ae_of_all _ fun y ↦ (hsum (f y)).symm)

end ContinuousLinearMap
