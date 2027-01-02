/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.TimeOrientation
public import TauCeti.Geometry.Manifold.Lorentzian.WarpedProd
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.ModelSpace
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Minkowski spacetime

For a finite-dimensional real inner product space `E`, Minkowski spacetime is `ℝ × E`, viewed as
a manifold modelled on itself, with the constant Lorentzian metric
`−dt² + ⟪dx, dx⟫` given at every point by the Minkowski form `TauCeti.minkowskiForm E`. It is the
flat model spacetime `ℝ^{1,n}`, `n = dim E`, of signature `(n, 1)`, and it is time oriented by the
constant timelike field `∂_t = (1, 0)`.

For this time orientation a tangent vector `(t, x)` is future-directed timelike exactly when
`‖x‖ < t`, and future-directed causal exactly when it is nonzero with `‖x‖ ≤ t`; the
past-directed vectors are those of the opposite orientation `[−∂_t]`. Minkowski space is
connected, so a timelike vector field defines the orientation `[∂_t]` as soon as its time
component is positive at one point, and every time orientation is `[∂_t]` or `[−∂_t]`.

## Main definitions

* `TauCeti.Manifold.minkowskiMetric E k`: the Minkowski metric on `ℝ × E`, a Lorentzian metric
  of every class `C^k`.
* `TauCeti.Manifold.minkowskiTimeOrientation E k`: its time orientation `[∂_t]`.
* `TauCeti.Manifold.minkowskiProdMetric E k` and
  `TauCeti.Manifold.minkowskiProdTimeOrientation E k`: the same metric and time orientation on the
  product of the manifolds `ℝ` and `E`, the Robertson–Walker spacetime of scale factor `1` and flat
  fibre.

## Main results

* `TauCeti.Manifold.minkowskiMetric_apply_eq_lorentzForm`: at every point the metric is the
  continuous bilinear form `TauCeti.lorentzForm`.
* `TauCeti.Manifold.toBilinForm_minkowskiMetric`: at every point the metric is the Minkowski
  form, and `TauCeti.Manifold.signature_minkowskiMetric`: its signature is `(dim E, 1)`.
* `TauCeti.Manifold.val_minkowskiMetric_apply`: the metric has constant coefficients,
  and `TauCeti.Manifold.sharp_minkowskiMetric_of_forall_apply_eq`: the sharp of the covector
  `(s, y) ↦ a s + ⟪b, y⟫` is `(-a, b)`.
* `TauCeti.Manifold.isFutureTimelike_minkowskiTimeOrientation_iff` and
  `TauCeti.Manifold.isFutureCausal_minkowskiTimeOrientation_iff`: the future-directed timelike
  and causal vectors, with the past-directed versions
  `TauCeti.Manifold.isFutureTimelike_neg_minkowskiTimeOrientation_iff` and
  `TauCeti.Manifold.isFutureCausal_neg_minkowskiTimeOrientation_iff`.
* `TauCeti.Manifold.mk_eq_minkowskiTimeOrientation_iff`: a timelike vector field defines `[∂_t]`
  iff its time component is positive at one point, and
  `TauCeti.Manifold.mk_eq_neg_minkowskiTimeOrientation_iff`: it defines `[−∂_t]` iff its time
  component is negative there.

Minkowski space is time-orientable, so by `TimeOrientation.eq_or_eq_neg` and
`TimeOrientation.card_eq_two` its time orientations are exactly `[∂_t]` and `[−∂_t]`; this and
the causal characters of `(1, 1)` and `(−1, 0)` in `ℝ^{1+1}` are checked at the end of the file.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 5, the section on
  timecones.
* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019), §1.3 and §1.7.
-/

public section

noncomputable section

open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold

open LorentzianMetric LorentzianMetric.TimeOrientation

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **Minkowski metric** on `ℝ × E`, for a finite-dimensional real inner product space `E`:
the constant Lorentzian metric `−dt² + ⟪dx, dx⟫` whose value at every point is the Lorentz form
`TauCeti.lorentzForm`, that is, the Minkowski form `TauCeti.minkowskiForm E`. It has every
regularity class `C^k`; omitting `k` gives the smooth metric. -/
def minkowskiMetric (k : ℕ∞ω := ∞) : LorentzianMetric 𝓘(ℝ, ℝ × E) (ℝ × E) k :=
  ⟨.const lorentzForm (toBilinForm_lorentzForm (E := E) ▸ isSymm_minkowskiForm)
      (toBilinForm_lorentzForm (E := E) ▸ nondegenerate_minkowskiForm),
    (ContMDiffNondegenerateMetric.isLorentzian_iff_signature _).2 fun x ↦ by
      rw [ContMDiffNondegenerateMetric.signature_const, toBilinForm_lorentzForm,
        sigNeg_minkowskiForm]⟩

variable {E} {k : ℕ∞ω}

/-- The Minkowski metric pairs tangent vectors `(t, x)` and `(s, y)` to `−ts + ⟪x, y⟫`. -/
@[simp]
theorem minkowskiMetric_apply (p : ℝ × E) (v w : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    minkowskiMetric E k p v w = minkowskiForm E v w := by
  rw [← val_apply, minkowskiMetric, ContMDiffNondegenerateMetric.const_apply,
    ← toBilinForm_lorentzForm]
  -- The two sides are `lorentzForm v w`, read at `v w : TangentSpace 𝓘(ℝ, ℝ × E) p = ℝ × E`.
  exact (ContinuousLinearMap.toBilinForm_apply lorentzForm v w).symm

/-- The Minkowski metric, as a nondegenerate metric, has the Lorentz form as its value at every
point. -/
theorem minkowskiMetric_apply_eq_lorentzForm (p : ℝ × E) (v w : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    (minkowskiMetric E k).val p v w = lorentzForm (E := E) v w := by
  rw [minkowskiMetric, ContMDiffNondegenerateMetric.const_apply]

/-- The Minkowski metric on tangent vectors given as elements `(t, x)` and `(s, y)` of `ℝ × E`:
the pairing is `−ts + ⟪x, y⟫`. -/
theorem minkowskiMetric_apply_eq_inner (p v w : ℝ × E) :
    minkowskiMetric E k p v w = -(v.1 * w.1) + inner ℝ v.2 w.2 :=
  (minkowskiMetric_apply p v w).trans (minkowskiForm_apply v w)

/-- **The Minkowski metric has constant coefficients**: on tangent vectors given as elements of
`ℝ × E` its value at every point is the continuous bilinear form `TauCeti.lorentzForm`. -/
theorem val_minkowskiMetric_apply (p v w : ℝ × E) :
    (minkowskiMetric E k).val p v w = lorentzForm v w := by
  rw [val_apply]
  refine (minkowskiMetric_apply p v w).trans ?_
  rw [← toBilinForm_lorentzForm, ContinuousLinearMap.toBilinForm_apply]

/-- **The sharp map on Minkowski space.** The covector `(s, y) ↦ a s + ⟪b, y⟫` has sharp
`(-a, b)`. -/
theorem sharp_minkowskiMetric_of_forall_apply_eq {p : ℝ × E} {a : ℝ} {b : E}
    {φ : ℝ × E →L[ℝ] ℝ} (hφ : ∀ v : ℝ × E, φ v = a * v.1 + ⟪b, v.2⟫_ℝ) :
    (minkowskiMetric E k).val.sharp p (φ : ℝ × E →ₗ[ℝ] ℝ) = ((-a, b) : ℝ × E) := by
  refine (((minkowskiMetric E k).val.eq_sharp_iff p _ _).2 fun w ↦ ?_).symm
  rw [val_apply]
  -- Read the tangent vector `w` as an element of `ℝ × E`.
  have key (v : ℝ × E) : minkowskiForm E (-a, b) v = φ v := by simp [hφ]
  exact (minkowskiMetric_apply p _ w).trans (key w)

/-- At every point, the bilinear form of the Minkowski metric is the Minkowski form. -/
@[simp]
theorem toBilinForm_minkowskiMetric (p : ℝ × E) :
    (minkowskiMetric E k p).toBilinForm = minkowskiForm E :=
  LinearMap.ext₂ fun v w ↦
    (ContinuousLinearMap.toBilinForm_apply _ v w).trans (minkowskiMetric_apply p v w)

/-- The Minkowski metric on `ℝ × E` has signature `(dim E, 1)` at every point. -/
@[simp]
theorem signature_minkowskiMetric (p : ℝ × E) :
    (minkowskiMetric E k).val.signature p = (Module.finrank ℝ E, 1) := by
  rw [minkowskiMetric, ContMDiffNondegenerateMetric.signature_const, toBilinForm_lorentzForm,
    sigPos_minkowskiForm, sigNeg_minkowskiForm]

/-- A tangent vector `(t, x)` of Minkowski space is timelike exactly when `‖x‖² < t²`. -/
theorem isTimelike_minkowskiMetric_iff {p : ℝ × E} (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    (minkowskiMetric E k p).toBilinForm.IsTimelike v ↔ ‖v.2‖ ^ 2 < v.1 ^ 2 :=
  (congrArg (·.IsTimelike v) (toBilinForm_minkowskiMetric p)).to_iff.trans
    (Prod.isTimelike_minkowskiForm_iff v)

/-- A tangent vector `(t, x)` of Minkowski space is causal exactly when it is nonzero and
`‖x‖ ≤ |t|`. -/
theorem isCausal_minkowskiMetric_iff {p : ℝ × E} (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    (minkowskiMetric E k p).toBilinForm.IsCausal v ↔ ‖v.2‖ ≤ |v.1| ∧ v ≠ 0 :=
  (congrArg (·.IsCausal v) (toBilinForm_minkowskiMetric p)).to_iff.trans
    (Prod.isCausal_minkowskiForm_iff v)

/-- The time direction `∂_t = (1, 0)` is timelike for the Minkowski metric at every point. -/
theorem isTimelike_minkowskiMetric_one_zero (p : ℝ × E) :
    (minkowskiMetric E k p).toBilinForm.IsTimelike ((1, 0) : ℝ × E) :=
  (isTimelike_minkowskiMetric_iff (p := p) (1, 0)).2 (by norm_num)

variable (E k) in
/-- The time orientation `[∂_t]` of Minkowski space: the class of the constant timelike vector
field `∂_t = (1, 0)`. -/
def minkowskiTimeOrientation : (minkowskiMetric E k).TimeOrientation :=
  mk (.const _ (1, 0) isTimelike_minkowskiMetric_one_zero)

instance : Nonempty (minkowskiMetric E k).TimeOrientation :=
  ⟨minkowskiTimeOrientation E k⟩

/-- The pairing of a tangent vector with `∂_t` is minus its time component. -/
private theorem minkowskiMetric_apply_one_zero (p : ℝ × E) (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    minkowskiMetric E k p v ((1, 0) : ℝ × E) = -v.1 :=
  -- `simp` does not see through `v : TangentSpace 𝓘(ℝ, ℝ × E) p` to the pair `ℝ × E`, so the
  -- computation is done for a pair `u` and then read at `v`.
  have key (u : ℝ × E) : minkowskiForm E u (1, 0) = -u.1 := by simp
  (minkowskiMetric_apply p v _).trans (key v)

/-- A tangent vector pairs negatively with `∂_t` exactly when its time component is positive. -/
private theorem minkowskiMetric_apply_one_zero_neg_iff (p : ℝ × E)
    (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    minkowskiMetric E k p v ((1, 0) : ℝ × E) < 0 ↔ 0 < v.1 := by
  rw [minkowskiMetric_apply_one_zero, neg_lt_zero]

/-- A timelike vector field on Minkowski space defines the time orientation `[∂_t]` iff its time
component is positive at some (equivalently, every) point. -/
theorem mk_eq_minkowskiTimeOrientation_iff (T : (minkowskiMetric E k).TimelikeVectorField)
    (p : ℝ × E) : mk T = minkowskiTimeOrientation E k ↔ 0 < (T p).1 := by
  rw [minkowskiTimeOrientation, mk_eq_mk_iff_apply_neg p, TimelikeVectorField.const_apply,
    minkowskiMetric_apply_one_zero_neg_iff]

/-- A timelike vector field on Minkowski space defines the time orientation `[−∂_t]` iff its
time component is negative at some (equivalently, every) point. -/
theorem mk_eq_neg_minkowskiTimeOrientation_iff (T : (minkowskiMetric E k).TimelikeVectorField)
    (p : ℝ × E) : mk T = -minkowskiTimeOrientation E k ↔ (T p).1 < 0 := by
  rw [← neg_eq_iff_eq_neg, neg_mk, mk_eq_minkowskiTimeOrientation_iff _ p,
    TimelikeVectorField.neg_apply]
  exact neg_pos

/-- **Future-directed timelike vectors of Minkowski space.** A tangent vector `(t, x)` is
future-directed timelike for `[∂_t]` exactly when `‖x‖ < t`. -/
theorem isFutureTimelike_minkowskiTimeOrientation_iff {p : ℝ × E}
    (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    (minkowskiTimeOrientation E k).IsFutureTimelike v ↔ ‖v.2‖ < v.1 := by
  rw [minkowskiTimeOrientation, isFutureTimelike_mk_iff, TimelikeVectorField.const_apply,
    minkowskiMetric_apply_one_zero_neg_iff, toBilinForm_minkowskiMetric]
  exact Prod.isTimelike_minkowskiForm_and_fst_pos_iff v

/-- **Future-directed causal vectors of Minkowski space.** A tangent vector `(t, x)` is
future-directed causal for `[∂_t]` exactly when it is nonzero and `‖x‖ ≤ t`. -/
theorem isFutureCausal_minkowskiTimeOrientation_iff {p : ℝ × E}
    (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    (minkowskiTimeOrientation E k).IsFutureCausal v ↔ ‖v.2‖ ≤ v.1 ∧ v ≠ 0 := by
  rw [minkowskiTimeOrientation, isFutureCausal_mk_iff, TimelikeVectorField.const_apply,
    minkowskiMetric_apply_one_zero_neg_iff, toBilinForm_minkowskiMetric]
  exact Prod.isCausal_minkowskiForm_and_fst_pos_iff v

/-- **Past-directed timelike vectors of Minkowski space.** A tangent vector `(t, x)` is
future-directed timelike for `[−∂_t]` exactly when `‖x‖ < -t`. -/
theorem isFutureTimelike_neg_minkowskiTimeOrientation_iff {p : ℝ × E}
    (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    (-minkowskiTimeOrientation E k).IsFutureTimelike v ↔ ‖v.2‖ < -v.1 := by
  -- As in `minkowskiMetric_apply_one_zero`, `simp` runs on a pair `u : ℝ × E`, read at `v`.
  have key (u : ℝ × E) : ‖(-u).2‖ < (-u).1 ↔ ‖u.2‖ < -u.1 := by simp
  exact (isFutureTimelike_neg_iff.trans (isFutureTimelike_minkowskiTimeOrientation_iff _)).trans
    (key v)

/-- **Past-directed causal vectors of Minkowski space.** A tangent vector `(t, x)` is
future-directed causal for `[−∂_t]` exactly when it is nonzero and `‖x‖ ≤ -t`. -/
theorem isFutureCausal_neg_minkowskiTimeOrientation_iff {p : ℝ × E}
    (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    (-minkowskiTimeOrientation E k).IsFutureCausal v ↔ ‖v.2‖ ≤ -v.1 ∧ v ≠ 0 := by
  -- As in `minkowskiMetric_apply_one_zero`, `simp` runs on a pair `u : ℝ × E`, read at `v`.
  have key (u : ℝ × E) : ‖(-u).2‖ ≤ (-u).1 ∧ -u ≠ 0 ↔ ‖u.2‖ ≤ -u.1 ∧ u ≠ 0 := by simp
  exact (isFutureCausal_neg_iff.trans (isFutureCausal_minkowskiTimeOrientation_iff _)).trans
    (key v)

/-! ### Minkowski space as a product manifold -/

section Prod

open Bundle

variable (E k) in
/-- **Minkowski space as a product manifold**: the Robertson–Walker metric `-dt² + ⟪dx, dx⟫` of
scale factor `1` on the product of the manifolds `ℝ` and `E`. The metric
`TauCeti.Manifold.minkowskiMetric` is the same metric on `ℝ × E` modelled on itself. -/
@[expose]
def minkowskiProdMetric : LorentzianMetric (𝓘(ℝ).prod 𝓘(ℝ, E)) (ℝ × E) k :=
  robertsonWalkerMetric (fun _ ↦ 1) contDiff_const (fun _ ↦ one_ne_zero)
    ((riemannianMetricVectorSpace E).ofLE le_top)

/-- Minkowski space as a product manifold is the Robertson–Walker spacetime of scale factor `1`
with flat fibre. -/
theorem minkowskiProdMetric_eq :
    minkowskiProdMetric E k =
      robertsonWalkerMetric (fun _ ↦ 1) contDiff_const (fun _ ↦ one_ne_zero)
        ((riemannianMetricVectorSpace E).ofLE le_top) :=
  (rfl)

/-- The metric of Minkowski space as a product manifold is the Minkowski form. -/
@[simp]
theorem minkowskiProdMetric_apply (p : ℝ × E) (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p) :
    minkowskiProdMetric E k p v w =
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
    (minkowskiProdMetric E k).val.signature p = (Module.finrank ℝ E, 1) := by
  rw [minkowskiProdMetric_eq, signature_robertsonWalkerMetric]

variable (E k) in
/-- The time orientation `[∂_t]` of Minkowski space as a product manifold. -/
def minkowskiProdTimeOrientation : (minkowskiProdMetric E k).TimeOrientation :=
  robertsonWalkerTimeOrientation _ _ _

/-- The time orientation `[∂_t]` of Minkowski space as a product manifold is that of the
Robertson–Walker spacetime. -/
theorem minkowskiProdTimeOrientation_eq :
    minkowskiProdTimeOrientation E k =
      robertsonWalkerTimeOrientation contDiff_const (fun _ ↦ one_ne_zero)
        ((riemannianMetricVectorSpace E).ofLE le_top) :=
  (rfl)

instance : Nonempty (minkowskiProdMetric E k).TimeOrientation :=
  ⟨minkowskiProdTimeOrientation E k⟩

/-- **Future-directed causal vectors of Minkowski space as a product manifold.** A tangent vector
is future-directed causal for `[∂_t]` exactly when it is causal and its time component is
positive. -/
theorem isFutureCausal_minkowskiProdTimeOrientation_iff {p : ℝ × E}
    {v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p} :
    (minkowskiProdTimeOrientation E k).IsFutureCausal v ↔
      (minkowskiProdMetric E k p).toBilinForm.IsCausal v ∧
        0 < NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 :=
  isFutureCausal_robertsonWalkerTimeOrientation_iff _ _ _

/-- **Future-directed timelike vectors of Minkowski space as a product manifold.** A tangent vector
is future-directed timelike for `[∂_t]` exactly when it is timelike and its time component is
positive. -/
theorem isFutureTimelike_minkowskiProdTimeOrientation_iff {p : ℝ × E}
    {v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p} :
    (minkowskiProdTimeOrientation E k).IsFutureTimelike v ↔
      (minkowskiProdMetric E k p).toBilinForm.IsTimelike v ∧
        0 < NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 :=
  isFutureTimelike_robertsonWalkerTimeOrientation_iff _ _ _

end Prod

/-! ### Checks in `ℝ^{1+1}` -/

/-- In `ℝ^{1+1}`, the vector `(1, 1)` is future-directed causal for `[∂_t]`, and it is null. -/
example (p : ℝ × ℝ) : (minkowskiTimeOrientation ℝ k).IsFutureCausal (x := p) (1, 1) ∧
    (minkowskiForm ℝ).IsNull ((1, 1) : ℝ × ℝ) :=
  have h : ((1, 1) : ℝ × ℝ) ≠ 0 := fun h ↦ one_ne_zero congr(Prod.fst $h)
  ⟨(isFutureCausal_minkowskiTimeOrientation_iff (p := p) (1, 1)).2 ⟨by norm_num, h⟩,
    (Prod.isNull_minkowskiForm_iff _).2 ⟨by norm_num, h⟩⟩

/-- In `ℝ^{1+1}`, the vector `(−1, 0)` is past-directed timelike: it is future-directed timelike
for `[−∂_t]`. -/
example (p : ℝ × ℝ) :
    (-minkowskiTimeOrientation ℝ k).IsFutureTimelike (x := p) (-1, 0) :=
  (isFutureTimelike_neg_minkowskiTimeOrientation_iff (p := p) (-1, 0)).2 (by norm_num)

/-- Every time orientation of Minkowski space `ℝ^{1+1}` is `[∂_t]` or `[−∂_t]`. -/
example (τ : (minkowskiMetric ℝ k).TimeOrientation) :
    τ = minkowskiTimeOrientation ℝ k ∨ τ = -minkowskiTimeOrientation ℝ k :=
  eq_or_eq_neg _ τ

/-- Minkowski space `ℝ^{1+1}` has exactly two time orientations. -/
example : Nat.card (minkowskiMetric ℝ k).TimeOrientation = 2 :=
  card_eq_two

end TauCeti.Manifold
