/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.TimeOrientation
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.ModelSpace
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.WarpedProd
public import TauCeti.Geometry.Manifold.VectorField.Prod
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Lorentzian warped products and Robertson–Walker spacetimes

Let `g` be a Lorentzian metric on `M`, `h` a Riemannian metric on `N`, both of class `C^k`, and
`f : M → ℝ` a nowhere vanishing function of class `C^k`. The warped product `M ×_f N`, with metric
`g + f² h`, is again Lorentzian: its signature at `(x, y)` is the sum of the signatures `(m, 1)`
of `g` and `(n, 0)` of `h`.

The base carries the time: a tangent vector `(v, w)` of the warped product that is causal has a
causal base component `v`, since `g(v, v) ≤ -f² h(w, w) ≤ 0`, and `v = 0` would force `w = 0`.
Every timelike vector field `T` of `g` lifts to the timelike vector field `(T, 0)` of the warped
product, which pairs with `(v, w)` as `T` pairs with `v`. So every time orientation `τ` of the base
lifts to a time orientation of the warped product, for which a vector is future-directed causal
(timelike) exactly when it is causal (timelike) and its base component is future-directed causal
for `τ`.

The *Robertson–Walker spacetime* with a nowhere vanishing scale factor `a : ℝ → ℝ`, defined for
all times, and Riemannian fibre `(N, h)` is the warped product of the time line `(ℝ, -dt²)` with
`(N, h)` and warping function `a`, carrying the metric `-dt² + a(t)² h`. It is time oriented by
`∂_t`, the lift of the time orientation `[∂_t]` of the time line, and a tangent vector is
future-directed causal exactly when it is causal and its time component is positive. With
`a = cosh` and the round sphere as fibre this is de Sitter space
(`TauCeti.Geometry.Manifold.Lorentzian.Model.DeSitter`), and with `a = 1` the static
spacetime `ℝ × N`. The fibre is an arbitrary Riemannian manifold, so these are the generalized
Robertson–Walker spacetimes whose time interval is all of `ℝ`; O'Neill's Robertson–Walker
spacetimes with time interval `ℝ` are the special case of a connected three-dimensional fibre of
constant curvature. Models over a proper open time interval are in
`TauCeti.Geometry.Manifold.Lorentzian.RobertsonWalker.Interval`.

## Main definitions

* `TauCeti.Manifold.LorentzianMetric.warpedProdTangentSpace`: the Lorentzian warped product
  `M ×_f N` of a Lorentzian metric and a Riemannian metric.
* `TauCeti.Manifold.LorentzianMetric.TimelikeVectorField.warpedProd` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.warpedProd`: the lifts of timelike vector
  fields and time orientations of the base to the warped product.
* `TauCeti.Manifold.timeLineMetric` and `TauCeti.Manifold.timeLineTimeOrientation`: the time line
  `(ℝ, -dt²)` and its time orientation `[∂_t]`.
* `TauCeti.Manifold.robertsonWalkerMetric` and `TauCeti.Manifold.robertsonWalkerTimeOrientation`:
  the Robertson–Walker spacetime `ℝ ×_a N` with metric `-dt² + a(t)² h`, and its time orientation
  `[∂_t]`.
* `TauCeti.Manifold.minkowskiProdMetric`: Minkowski space `ℝ × E` as a product manifold, the
  Robertson–Walker spacetime of scale factor `1` and flat fibre.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLorentzian.warpedProdTangentSpace`: the warped
  product of a Lorentzian metric with a metric of negative index zero is Lorentzian.
* `TauCeti.Manifold.LorentzianMetric.isCausal_fst_of_isCausal_warpedProdTangentSpace`: causal
  vectors of the warped product have causal base components.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureCausal_warpedProd_iff` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureTimelike_warpedProd_iff`: the
  future-directed vectors of a lifted time orientation.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.warpedProd_neg` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.warpedProd_injective`: lifting commutes with
  reversal and, for a nonempty fibre, is injective.
* `TauCeti.Manifold.isFutureCausal_robertsonWalkerTimeOrientation_iff` and
  `TauCeti.Manifold.isFutureTimelike_robertsonWalkerTimeOrientation_iff`: a tangent vector of a
  Robertson–Walker spacetime is future-directed causal (timelike) exactly when it is causal
  (timelike) with positive time component.

* `TauCeti.Manifold.signature_robertsonWalkerMetric`: a Robertson–Walker spacetime with
  `n`-dimensional fibre has signature `(n, 1)`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 7, Definition 33 (warped products), and Chapter 12 (Robertson–Walker spacetimes, there
  with a fibre of constant curvature).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] {k : ℕ∞ω}

/-- **The warped product of a Lorentzian metric with a metric of negative index zero is
Lorentzian**, for a finite-dimensional fibre: the signatures of the factors add, and the warping
function does not change them. -/
theorem ContMDiffNondegenerateMetric.IsLorentzian.warpedProdTangentSpace
    [FiniteDimensional ℝ F]
    {g₁ : ContMDiffNondegenerateMetric (I := I) (M := M) k} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) k f) (hf₀ : ∀ x, f x ≠ 0)
    {g₂ : ContMDiffNondegenerateMetric (I := J) (M := N) k} (h₁ : g₁.IsLorentzian)
    (h₂ : ∀ y, (g₂.signature y).2 = 0) :
    (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLorentzian :=
  (ContMDiffNondegenerateMetric.isLorentzian_iff_signature _).2 fun p ↦ by
    -- The base is finite-dimensional, since it carries a Lorentzian form.
    have : FiniteDimensional ℝ E := (g₁.isLorentzian_iff.mp h₁ p.1).finiteDimensional
    rw [ContMDiffNondegenerateMetric.signature_warpedProdTangentSpace, Prod.snd_add,
      (ContMDiffNondegenerateMetric.isLorentzian_iff_signature _).1 h₁ p.1, h₂ p.2]

namespace LorentzianMetric

variable [FiniteDimensional ℝ F]

/-- The **Lorentzian warped product** `M ×_f N` of a Lorentzian metric `g` on `M` and a Riemannian
metric `h` on `N`, with a nowhere vanishing warping function `f : M → ℝ`, all of class `C^k`: the
Lorentzian metric `g + f² h` on `M × N`, pairing `(v₁, v₂)` and `(w₁, w₂)` at `(x, y)` as
`g x v₁ w₁ + f(x)² h y v₂ w₂`. -/
def warpedProdTangentSpace (g : LorentzianMetric I M k) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) k f)
    (hf₀ : ∀ x, f x ≠ 0) (h : ContMDiffRiemannianMetric J k F (fun y : N ↦ TangentSpace J y)) :
    LorentzianMetric (I.prod J) (M × N) k :=
  ⟨g.val.warpedProdTangentSpace f hf hf₀ h.toNondegenerateMetric,
    g.property.warpedProdTangentSpace hf hf₀ fun y ↦ by
      rw [ContMDiffRiemannianMetric.signature_toNondegenerateMetric]⟩

variable (g : LorentzianMetric I M k) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) k f)
  (hf₀ : ∀ x, f x ≠ 0) (h : ContMDiffRiemannianMetric J k F (fun y : N ↦ TangentSpace J y))

/-- The Lorentzian warped product is the warped product of the underlying nondegenerate
metrics. -/
@[simp]
theorem val_warpedProdTangentSpace :
    (g.warpedProdTangentSpace f hf hf₀ h).val =
      g.val.warpedProdTangentSpace f hf hf₀ h.toNondegenerateMetric :=
  (rfl)

/-- The Lorentzian warped product pairs tangent vectors factor by factor, with the fibre
rescaled by the square of the warping function. -/
@[simp]
theorem warpedProdTangentSpace_apply (p : M × N) (v w : TangentSpace (I.prod J) p) :
    g.warpedProdTangentSpace f hf hf₀ h p v w =
      g p.1 (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        f p.1 ^ 2 * h.inner p.2 (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [← val_apply, val_warpedProdTangentSpace,
    ContMDiffNondegenerateMetric.warpedProdTangentSpace_apply,
    ContMDiffRiemannianMetric.toNondegenerateMetric_apply, val_apply]

/-- **Causal vectors of a Lorentzian warped product have causal base components**: if `(v, w)`
is causal then `g(v, v) ≤ -f² h(w, w) ≤ 0`, and `v ≠ 0` since otherwise `w = 0` too. -/
theorem isCausal_fst_of_isCausal_warpedProdTangentSpace {p : M × N}
    {v : TangentSpace (I.prod J) p}
    (hv : (g.warpedProdTangentSpace f hf hf₀ h p).toBilinForm.IsCausal v) :
    (g p.1).toBilinForm.IsCausal (tangentSpaceProdEquiv p v).1 := by
  rw [LinearMap.BilinForm.isCausal_iff, ContinuousLinearMap.toBilinForm_apply,
    warpedProdTangentSpace_apply] at hv
  rw [LinearMap.BilinForm.isCausal_iff, ContinuousLinearMap.toBilinForm_apply]
  have hfib : 0 ≤ f p.1 ^ 2 * h.inner p.2 (tangentSpaceProdEquiv p v).2
      (tangentSpaceProdEquiv p v).2 :=
    mul_nonneg (sq_nonneg _) (h.toRiemannianMetric.inner_self_nonneg _ _)
  refine ⟨by linarith [hv.1], fun hv₁ ↦ hv.2 ?_⟩
  -- With `v₁ = 0` the pairing is `f² h(v₂, v₂) ≤ 0`, so `v₂ = 0` by positivity of `h`.
  simp only [hv₁, map_zero, zero_add] at hv
  have hv₂ : h.inner p.2 (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p v).2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hv.1 (pow_pos (abs_pos.mpr (hf₀ p.1)) 2 |>.trans_eq (sq_abs _))
  have hv₂' : (tangentSpaceProdEquiv p v).2 = 0 := by
    by_contra hne
    exact (h.pos p.2 _ hne).not_ge hv₂
  exact (map_eq_zero_iff _ (tangentSpaceProdEquiv p).injective).mp (Prod.ext hv₁ hv₂')

namespace TimelikeVectorField

variable {g}

/-- The **lift of a timelike vector field** `T` of the base to the Lorentzian warped product: the
timelike vector field `(T, 0)`. -/
def warpedProd (T : g.TimelikeVectorField) :
    (g.warpedProdTangentSpace f hf hf₀ h).TimelikeVectorField where
  toFun := prodVectorField T 0
  continuous_toFun := by
    have hT : ContMDiff I I.tangent 0 fun x ↦ TotalSpace.mk' E (E := TangentSpace I) x (T x) :=
      contMDiff_zero_iff.mpr T.continuous
    have h0 : ContMDiff J J.tangent 0
        fun y ↦ TotalSpace.mk' F (E := TangentSpace J) y ((0 : Π y : N, TangentSpace J y) y) :=
      contMDiff_zeroSection ℝ (TangentSpace J)
    exact contMDiff_zero_iff.mp (contMDiff_prodVectorField hT h0)
  isTimelike_toFun p := by
    rw [LinearMap.BilinForm.isTimelike_iff, ContinuousLinearMap.toBilinForm_apply,
      warpedProdTangentSpace_apply, tangentSpaceProdEquiv_prodVectorField]
    simpa using T.apply_self_neg p.1

/-- The lift of `T` is the product field `(T, 0)`. -/
@[simp]
theorem warpedProd_apply (T : g.TimelikeVectorField) (p : M × N) :
    T.warpedProd hf hf₀ h p = prodVectorField T 0 p :=
  (rfl)

/-- The lift of `T` pairs with a tangent vector of the warped product as `T` pairs with its base
component. -/
theorem warpedProdTangentSpace_apply_warpedProd (T : g.TimelikeVectorField) (p : M × N)
    (v : TangentSpace (I.prod J) p) :
    g.warpedProdTangentSpace f hf hf₀ h p v (T.warpedProd hf hf₀ h p) =
      g p.1 (tangentSpaceProdEquiv p v).1 (T p.1) := by
  rw [warpedProdTangentSpace_apply, warpedProd_apply, tangentSpaceProdEquiv_prodVectorField]
  simp

/-- Lifting commutes with negation. -/
@[simp]
theorem warpedProd_neg (T : g.TimelikeVectorField) :
    (-T).warpedProd hf hf₀ h = -T.warpedProd hf hf₀ h :=
  ext fun p ↦ (tangentSpaceProdEquiv p).injective <| by
    -- Both sides have components `(-T p.1, 0) = (-T p.1, -0)`.
    simp only [TimelikeVectorField.neg_apply, map_neg, warpedProd_apply,
      tangentSpaceProdEquiv_prodVectorField, Prod.neg_mk, Pi.zero_apply, neg_zero]

end TimelikeVectorField

namespace TimeOrientation

variable {g}

/-- The **lift of a time orientation** `[T]` of the base to the Lorentzian warped product: the
time orientation `[(T, 0)]`. -/
def warpedProd : g.TimeOrientation → (g.warpedProdTangentSpace f hf hf₀ h).TimeOrientation :=
  lift (fun T ↦ mk (T.warpedProd hf hf₀ h)) fun _ _ hT ↦ mk_eq_mk_iff.mpr fun p ↦ by
    rw [TimelikeVectorField.warpedProdTangentSpace_apply_warpedProd,
      TimelikeVectorField.warpedProd_apply, tangentSpaceProdEquiv_prodVectorField]
    exact TimelikeVectorField.equiv_iff.mp hT p.1

/-- The lift of `[T]` is `[(T, 0)]`. -/
@[simp]
theorem warpedProd_mk (T : g.TimelikeVectorField) :
    (mk T).warpedProd hf hf₀ h = mk (T.warpedProd hf hf₀ h) :=
  lift_mk _ _ T

/-- A warped product with a time-orientable base is time-orientable. -/
instance [Nonempty g.TimeOrientation] :
    Nonempty (g.warpedProdTangentSpace f hf hf₀ h).TimeOrientation :=
  ⟨(Classical.arbitrary g.TimeOrientation).warpedProd hf hf₀ h⟩

/-- Lifting commutes with reversing the time orientation. -/
@[simp]
theorem warpedProd_neg (τ : g.TimeOrientation) :
    (-τ).warpedProd hf hf₀ h = -τ.warpedProd hf hf₀ h := by
  induction τ using TimeOrientation.ind with | h T => ?_
  simp

/-- For a nonempty fibre, distinct time orientations of the base have distinct lifts. -/
theorem warpedProd_injective [Nonempty N] :
    Function.Injective (warpedProd (g := g) hf hf₀ h) := by
  intro τ τ' hττ'
  induction τ using TimeOrientation.ind with | h T => ?_
  induction τ' using TimeOrientation.ind with | h T' => ?_
  obtain ⟨y⟩ := ‹Nonempty N›
  refine mk_eq_mk_iff.mpr fun x ↦ ?_
  have := mk_eq_mk_iff.mp (by simpa using hττ') (x, y)
  rwa [TimelikeVectorField.warpedProdTangentSpace_apply_warpedProd,
    TimelikeVectorField.warpedProd_apply, tangentSpaceProdEquiv_prodVectorField] at this

variable {τ : g.TimeOrientation} {p : M × N} {v : TangentSpace (I.prod J) p}

/-- **Future-directed causal vectors of a lifted time orientation.** A tangent vector of the
warped product is future-directed causal for the lift of `τ` exactly when it is causal and its
base component is future-directed causal for `τ`. -/
theorem isFutureCausal_warpedProd_iff :
    (τ.warpedProd hf hf₀ h).IsFutureCausal v ↔
      (g.warpedProdTangentSpace f hf hf₀ h p).toBilinForm.IsCausal v ∧
        τ.IsFutureCausal (tangentSpaceProdEquiv p v).1 := by
  induction τ using TimeOrientation.ind with | h T => ?_
  rw [warpedProd_mk, isFutureCausal_mk_iff, isFutureCausal_mk_iff,
    TimelikeVectorField.warpedProdTangentSpace_apply_warpedProd]
  exact ⟨fun hv ↦ ⟨hv.1, g.isCausal_fst_of_isCausal_warpedProdTangentSpace hf hf₀ h hv.1, hv.2⟩,
    fun hv ↦ ⟨hv.1, hv.2.2⟩⟩

/-- **Future-directed timelike vectors of a lifted time orientation.** A tangent vector of the
warped product is future-directed timelike for the lift of `τ` exactly when it is timelike and its
base component is future-directed causal for `τ`. -/
theorem isFutureTimelike_warpedProd_iff :
    (τ.warpedProd hf hf₀ h).IsFutureTimelike v ↔
      (g.warpedProdTangentSpace f hf hf₀ h p).toBilinForm.IsTimelike v ∧
        τ.IsFutureCausal (tangentSpaceProdEquiv p v).1 := by
  rw [isFutureTimelike_iff, isFutureCausal_warpedProd_iff]
  exact ⟨fun hv ↦ ⟨hv.1, hv.2.2⟩, fun hv ↦ ⟨hv.1, hv.1.isCausal, hv.2⟩⟩

end TimeOrientation

end LorentzianMetric

/-! ### The time line and Robertson–Walker spacetimes -/

variable (k) in
/-- The **time line** `(ℝ, -dt²)`: the real line with the constant Lorentzian metric pairing
tangent vectors `s` and `t` to `-st`. It has every regularity class `C^k`. -/
def timeLineMetric : LorentzianMetric 𝓘(ℝ) ℝ k :=
  have hL : (-ContinuousLinearMap.mul ℝ ℝ).toBilinForm.IsLorentzian := by
    have : (-ContinuousLinearMap.mul ℝ ℝ).toBilinForm = -LinearMap.mul ℝ ℝ := by
      ext
      simp
    rw [this]
    exact LinearMap.BilinForm.isLorentzian_neg_mul
  ⟨.const _ hL.isSymm hL.nondegenerate,
    (ContMDiffNondegenerateMetric.isLorentzian_iff_signature _).2 fun _ ↦ by
      rw [ContMDiffNondegenerateMetric.signature_const, hL.sigNeg_eq_one]⟩

/-- The time line pairs tangent vectors `s` and `t` to `-st`. -/
@[simp]
theorem timeLineMetric_apply (t : ℝ) (v w : TangentSpace 𝓘(ℝ) t) :
    timeLineMetric k t v w =
      -(NormedSpace.fromTangentSpace t v * NormedSpace.fromTangentSpace t w) := by
  rw [← LorentzianMetric.val_apply, timeLineMetric, ContMDiffNondegenerateMetric.const_apply]
  -- Read the tangent vectors in the model `ℝ` through `NormedSpace.fromTangentSpace t`. This
  -- backwards use of the `rfl` lemma `fromTangentSpace_apply` crosses the definitional equality
  -- `TangentSpace 𝓘(ℝ) t = ℝ`: `neg_apply` and `mul_apply'` are stated for `ℝ`, and do not match
  -- the tangent vectors `v`, `w` until they are seen as elements of `ℝ`.
  conv_lhs =>
    rw [← NormedSpace.fromTangentSpace_apply t v, ← NormedSpace.fromTangentSpace_apply t w]
  rw [neg_apply, neg_apply, ContinuousLinearMap.mul_apply']

/-- The time line has signature `(0, 1)`. -/
@[simp]
theorem signature_timeLineMetric (t : ℝ) : (timeLineMetric k).val.signature t = (0, 1) := by
  have h := ((timeLineMetric k).isLorentzian t).sigPos_add_one
  rw [finrank_tangentSpace, Module.finrank_self, ← LorentzianMetric.val_apply] at h
  exact Prod.ext ((ContMDiffNondegenerateMetric.signature_fst _ _).trans (by simpa using h))
    ((timeLineMetric k).val.isLorentzian_iff_signature.mp (timeLineMetric k).property t)

/-- The pairing of a tangent vector of the time line with `∂_t = 1` is minus the vector. -/
private theorem timeLineMetric_apply_one (t : ℝ) (v : TangentSpace 𝓘(ℝ) t) :
    timeLineMetric k t v (1 : ℝ) = -NormedSpace.fromTangentSpace t v := by
  have h := timeLineMetric_apply (k := k) t v ((NormedSpace.fromTangentSpace t).symm 1)
  rw [ContinuousLinearEquiv.apply_symm_apply, mul_one,
    NormedSpace.fromTangentSpace_symm_apply] at h
  exact h

/-- The unit vector `∂_t` is timelike on the time line. -/
theorem isTimelike_timeLineMetric_one (t : ℝ) :
    (timeLineMetric k t).toBilinForm.IsTimelike (1 : ℝ) :=
  LinearMap.BilinForm.isTimelike_iff.mpr <|
    ((ContinuousLinearMap.toBilinForm_apply _ _ _).trans (timeLineMetric_apply_one t 1)).trans_lt
      (neg_neg_iff_pos.mpr zero_lt_one)

variable (k) in
/-- The time orientation `[∂_t]` of the time line: the class of the constant timelike field
`∂_t = 1`. -/
def timeLineTimeOrientation : (timeLineMetric k).TimeOrientation :=
  LorentzianMetric.TimeOrientation.mk (.const _ 1 isTimelike_timeLineMetric_one)

/-- The time orientation `[∂_t]` of the time line is the class of the constant field `∂_t = 1`. -/
theorem timeLineTimeOrientation_eq_mk :
    timeLineTimeOrientation k =
      LorentzianMetric.TimeOrientation.mk (.const _ 1 isTimelike_timeLineMetric_one) :=
  (rfl)

instance : Nonempty (timeLineMetric k).TimeOrientation :=
  ⟨timeLineTimeOrientation k⟩

/-- A tangent vector of the time line is future-directed causal for `[∂_t]` exactly when it is
positive. -/
@[simp]
theorem isFutureCausal_timeLineTimeOrientation_iff {t : ℝ} {v : TangentSpace 𝓘(ℝ) t} :
    (timeLineTimeOrientation k).IsFutureCausal v ↔ 0 < NormedSpace.fromTangentSpace t v := by
  simp only [timeLineTimeOrientation_eq_mk, LorentzianMetric.TimeOrientation.isFutureCausal_mk_iff,
    LorentzianMetric.TimelikeVectorField.const_apply, LinearMap.BilinForm.isCausal_iff,
    ContinuousLinearMap.toBilinForm_apply, timeLineMetric_apply, timeLineMetric_apply_one,
    ← (NormedSpace.fromTangentSpace t).map_ne_zero_iff]
  constructor
  · rintro ⟨-, hv⟩
    exact neg_neg_iff_pos.mp hv
  · intro hv
    exact ⟨⟨by nlinarith, hv.ne'⟩, neg_neg_iff_pos.mpr hv⟩

/-- A tangent vector of the time line is future-directed timelike for `[∂_t]` exactly when it is
positive. -/
@[simp]
theorem isFutureTimelike_timeLineTimeOrientation_iff {t : ℝ} {v : TangentSpace 𝓘(ℝ) t} :
    (timeLineTimeOrientation k).IsFutureTimelike v ↔ 0 < NormedSpace.fromTangentSpace t v := by
  rw [LorentzianMetric.TimeOrientation.isFutureTimelike_iff,
    isFutureCausal_timeLineTimeOrientation_iff, and_iff_right_iff_imp]
  intro hv
  rw [LinearMap.BilinForm.isTimelike_iff, ContinuousLinearMap.toBilinForm_apply,
    timeLineMetric_apply]
  exact neg_neg_iff_pos.mpr (mul_pos hv hv)

variable [FiniteDimensional ℝ F]

/-- The **Robertson–Walker spacetime** `ℝ ×_a N` over the whole time line, with nowhere vanishing
scale factor `a : ℝ → ℝ` and Riemannian fibre `(N, h)`, all of class `C^k`: the Lorentzian warped
product of the time line `(ℝ, -dt²)` with `(N, h)`, carrying the metric `-dt² + a(t)² h`. -/
@[expose]
def robertsonWalkerMetric (a : ℝ → ℝ) (ha : ContDiff ℝ k a) (ha₀ : ∀ t, a t ≠ 0)
    (h : ContMDiffRiemannianMetric J k F (fun y : N ↦ TangentSpace J y)) :
    LorentzianMetric (𝓘(ℝ).prod J) (ℝ × N) k :=
  (timeLineMetric k).warpedProdTangentSpace a ha.contMDiff ha₀ h

variable {a : ℝ → ℝ} (ha : ContDiff ℝ k a) (ha₀ : ∀ t, a t ≠ 0)
  (h : ContMDiffRiemannianMetric J k F (fun y : N ↦ TangentSpace J y))

/-- The Robertson–Walker spacetime is the Lorentzian warped product of the time line with the
fibre. -/
theorem robertsonWalkerMetric_eq :
    robertsonWalkerMetric a ha ha₀ h =
      (timeLineMetric k).warpedProdTangentSpace a ha.contMDiff ha₀ h :=
  (rfl)

/-- The Robertson–Walker metric pairs tangent vectors `(s, v)` and `(t, w)` at `(τ, y)` to
`-st + a(τ)² h(v, w)`. -/
@[simp]
theorem robertsonWalkerMetric_apply (p : ℝ × N) (v w : TangentSpace (𝓘(ℝ).prod J) p) :
    robertsonWalkerMetric a ha ha₀ h p v w =
      -(NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 *
          NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1) +
        a p.1 ^ 2 * h.inner p.2 (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [robertsonWalkerMetric_eq, LorentzianMetric.warpedProdTangentSpace_apply,
    timeLineMetric_apply]

/-- A Robertson–Walker spacetime with `n`-dimensional fibre has signature `(n, 1)`. -/
@[simp]
theorem signature_robertsonWalkerMetric (p : ℝ × N) :
    (robertsonWalkerMetric a ha ha₀ h).val.signature p = (Module.finrank ℝ F, 1) := by
  rw [robertsonWalkerMetric_eq, LorentzianMetric.val_warpedProdTangentSpace,
    ContMDiffNondegenerateMetric.signature_warpedProdTangentSpace, signature_timeLineMetric,
    ContMDiffRiemannianMetric.signature_toNondegenerateMetric, Prod.mk_add_mk, zero_add, add_zero]

/-- The time orientation `[∂_t]` of a Robertson–Walker spacetime: the lift of the time orientation
`[∂_t]` of the time line, the class of the timelike vector field `∂_t = (1, 0)`. -/
def robertsonWalkerTimeOrientation : (robertsonWalkerMetric a ha ha₀ h).TimeOrientation :=
  (timeLineTimeOrientation k).warpedProd ha.contMDiff ha₀ h

/-- The time orientation `[∂_t]` of a Robertson–Walker spacetime is the lift of the time
orientation `[∂_t]` of the time line. -/
theorem robertsonWalkerTimeOrientation_eq :
    robertsonWalkerTimeOrientation ha ha₀ h =
      (timeLineTimeOrientation k).warpedProd ha.contMDiff ha₀ h :=
  (rfl)

/-- A Robertson–Walker spacetime is time-orientable. The warped-product instance does not apply
directly, since instance search does not unfold `robertsonWalkerMetric`. -/
instance : Nonempty (robertsonWalkerMetric a ha ha₀ h).TimeOrientation :=
  ⟨robertsonWalkerTimeOrientation ha ha₀ h⟩

/-- **Future-directed causal vectors of a Robertson–Walker spacetime.** A tangent vector is
future-directed causal for `[∂_t]` exactly when it is causal and its time component is
positive. -/
theorem isFutureCausal_robertsonWalkerTimeOrientation_iff {p : ℝ × N}
    {v : TangentSpace (𝓘(ℝ).prod J) p} :
    (robertsonWalkerTimeOrientation ha ha₀ h).IsFutureCausal v ↔
      (robertsonWalkerMetric a ha ha₀ h p).toBilinForm.IsCausal v ∧
        0 < NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 :=
  (LorentzianMetric.TimeOrientation.isFutureCausal_warpedProd_iff ha.contMDiff ha₀ h).trans
    (and_congr_right' isFutureCausal_timeLineTimeOrientation_iff)

/-- **Future-directed timelike vectors of a Robertson–Walker spacetime.** A tangent vector is
future-directed timelike for `[∂_t]` exactly when it is timelike and its time component is
positive. -/
theorem isFutureTimelike_robertsonWalkerTimeOrientation_iff {p : ℝ × N}
    {v : TangentSpace (𝓘(ℝ).prod J) p} :
    (robertsonWalkerTimeOrientation ha ha₀ h).IsFutureTimelike v ↔
      (robertsonWalkerMetric a ha ha₀ h p).toBilinForm.IsTimelike v ∧
        0 < NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 :=
  (LorentzianMetric.TimeOrientation.isFutureTimelike_warpedProd_iff ha.contMDiff ha₀ h).trans
    (and_congr_right' isFutureCausal_timeLineTimeOrientation_iff)

/-! ### Minkowski space as a product manifold -/

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (k) in
/-- **Minkowski space as a product manifold**: the Robertson–Walker metric `-dt² + ⟪dx, dx⟫` of
scale factor `1` on the product of the manifolds `ℝ` and `E`. The metric
`TauCeti.Manifold.minkowskiMetric` is the same metric on `ℝ × E` modelled on itself. -/
def minkowskiProdMetric : LorentzianMetric (𝓘(ℝ).prod 𝓘(ℝ, E)) (ℝ × E) k :=
  robertsonWalkerMetric (fun _ ↦ 1) contDiff_const (fun _ ↦ one_ne_zero)
    ((riemannianMetricVectorSpace E).ofLE le_top)

/-- Minkowski space as a product manifold is the Robertson–Walker spacetime of scale factor `1`
with flat fibre. -/
theorem minkowskiProdMetric_eq :
    minkowskiProdMetric k E =
      robertsonWalkerMetric (fun _ ↦ 1) contDiff_const (fun _ ↦ one_ne_zero)
        ((riemannianMetricVectorSpace E).ofLE le_top) :=
  (rfl)

variable {E}

/-- The metric of Minkowski space as a product manifold is the Minkowski form. -/
theorem minkowskiProdMetric_apply (p : ℝ × E) (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p) :
    minkowskiProdMetric k E p v w =
      minkowskiForm E
        (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1,
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2)
        (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1,
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2) := by
  rw [minkowskiProdMetric_eq, robertsonWalkerMetric_apply, ContMDiffRiemannianMetric.ofLE_inner,
    riemannianMetricVectorSpace_inner, minkowskiForm_apply, one_pow, one_mul]

/-- Minkowski space `ℝ × E` as a product manifold has signature `(dim E, 1)`. -/
@[simp]
theorem signature_minkowskiProdMetric (p : ℝ × E) :
    (minkowskiProdMetric k E).val.signature p = (Module.finrank ℝ E, 1) := by
  rw [minkowskiProdMetric_eq, signature_robertsonWalkerMetric]

/-! ### Checks -/

/-- With a connected fibre, every time orientation of a Robertson–Walker spacetime is `[∂_t]` or
`[−∂_t]`. -/
example [ConnectedSpace N] (τ : (robertsonWalkerMetric a ha ha₀ h).TimeOrientation) :
    τ = robertsonWalkerTimeOrientation ha ha₀ h ∨ τ = -robertsonWalkerTimeOrientation ha ha₀ h :=
  LorentzianMetric.TimeOrientation.eq_or_eq_neg _ τ

/-- With a connected fibre, a Robertson–Walker spacetime has exactly two time orientations. -/
example [ConnectedSpace N] : Nat.card (robertsonWalkerMetric a ha ha₀ h).TimeOrientation = 2 :=
  LorentzianMetric.TimeOrientation.card_eq_two

/-- In the Robertson–Walker spacetime `-dt² + cosh² t h` (de Sitter space when `(N, h)` is the
unit round sphere), a tangent vector `∂_t + v` at time `0` with `h(v, v) = 1` is null and
future-directed: `-1 + cosh² 0 · 1 = 0`. -/
example {y : N} {v : TangentSpace J y} (hv : h.inner y v v = 1)
    {w : TangentSpace (𝓘(ℝ).prod J) ((0 : ℝ), y)}
    (hw : tangentSpaceProdEquiv _ w = ((NormedSpace.fromTangentSpace 0).symm 1, v)) :
    (robertsonWalkerTimeOrientation (k := k) Real.contDiff_cosh
      (fun t ↦ (Real.cosh_pos t).ne') h).IsFutureCausal w ∧
    robertsonWalkerMetric (k := k) Real.cosh Real.contDiff_cosh
      (fun t ↦ (Real.cosh_pos t).ne') h ((0 : ℝ), y) w w = 0 := by
  have hnull : robertsonWalkerMetric (k := k) Real.cosh Real.contDiff_cosh
      (fun t ↦ (Real.cosh_pos t).ne') h ((0 : ℝ), y) w w = 0 := by
    rw [robertsonWalkerMetric_apply, hw]
    simp [hv]
  refine ⟨(isFutureCausal_robertsonWalkerTimeOrientation_iff _ _ _).mpr ⟨?_, ?_⟩, hnull⟩
  · refine LinearMap.BilinForm.isCausal_iff.mpr
      ⟨((ContinuousLinearMap.toBilinForm_apply _ _ _).trans hnull).le, fun hw0 ↦ ?_⟩
    rw [hw0, map_zero] at hw
    have h1 := congr(NormedSpace.fromTangentSpace (0 : ℝ) $(hw).1)
    simp at h1
  · rw [hw, ContinuousLinearEquiv.apply_symm_apply]
    exact zero_lt_one

end TauCeti.Manifold
