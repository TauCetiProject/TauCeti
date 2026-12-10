/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Energy.Surface
public import TauCeti.Geometry.Symplectic.Wirtinger
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The metric area of a map from a surface

Let `(C, j)` be a surface with an almost complex structure, `X` a manifold with a smooth two-form
`form` and an almost complex structure `J`, and `u : C → X`. Measure tangent vectors of `X` with
the symmetrization `g(v, w) = ½ (form(v, J w) + form(w, J v))` of `form(·, J ·)`, the metric
associated with a taming form. The **wedge norm** `|v ∧ w|_g`
(`TauCeti.SmoothTwoForm.wedgeNorm`) is the square root of the Gram determinant
`g(v, v) g(w, w) - g(v, w)²`; for a compatible pair it is the linear wedge norm
`TauCeti.SymplecticForm.wedgeNorm` of the tangent space
(`TauCeti.SmoothTwoForm.Compatible.wedgeNorm_eq`).

The **area form** of `u` (`TauCeti.SmoothTwoForm.areaForm`) is the top form on `C` whose value on
every frame `(e, j e)` of a tangent plane is `|du e ∧ du (j e)|_g`
(`TauCeti.SmoothTwoForm.areaForm_apply_frame`). Such a top form exists because changing `e` to
`a e + b j e` multiplies both the wedge norm and every top form on the frame by `a² + b²`. On a
surface oriented so that the frames `(e, j e)` are positive, the **metric area** of `u`
(`TauCeti.SmoothTwoForm.area`) is the integral of its area form, the closed-surface counterpart of
the planar metric area `TauCeti.SymplecticForm.stdComplexLineArea`. The area form of a `C¹` map is
continuous
(`TauCeti.SmoothTwoForm.isSmoothForm_areaForm`), so on a compact surface all three integrals below
exist.

On every frame `(e, j e)` the pulled-back form, the area form and the energy form
`TauCeti.SmoothTwoForm.energyForm` satisfy

`form(du e, du (j e)) ≤ |du e ∧ du (j e)|_g ≤ ½ (|du e|² + |du (j e)|²)`.

The second inequality only needs `form` to tame `J`, and is an equality exactly when `du` is
conformal on the frame: `du e` and `du (j e)` are `g`-orthogonal of equal length. The first is
Wirtinger's inequality for a compatible pair, and is an equality exactly when `du e = 0` or
`du (j e) = a du e + b J du e` with `b ≥ 0`: either `du` has rank at most one, or its image plane
is a `J`-complex line with its complex orientation. Integrating over a compact surface gives

`∫_C u^* form ≤ Area_g(u) ≤ E(u)`

(`TauCeti.SmoothTwoForm.Compatible.integralTopForm_mpullback_le_area`,
`TauCeti.SmoothTwoForm.Tames.area_le_energy`). Each is an equality exactly when the corresponding
pointwise inequality is an equality on every frame
(`TauCeti.SmoothTwoForm.Compatible.integralTopForm_mpullback_eq_area_iff`,
`TauCeti.SmoothTwoForm.Tames.area_eq_energy_iff`). Both are equalities exactly for
pseudoholomorphic maps (`TauCeti.SmoothTwoForm.Compatible.energy_eq_area_and_area_eq_iff`), by the
equality case `TauCeti.SmoothTwoForm.Compatible.energy_eq_integralTopForm_mpullback_iff` of the
outer inequality.

## Main definitions

* `TauCeti.SmoothTwoForm.wedgeNorm`: the norm `|v ∧ w|_g` of a wedge of two tangent vectors.
* `TauCeti.SmoothTwoForm.areaForm`: the area form of a map from a surface.
* `TauCeti.SmoothTwoForm.area`: the metric area of a map from an oriented surface.

## Main results

* `TauCeti.SmoothTwoForm.areaForm_apply_frame`: the area form on a frame `(e, j e)`.
* `TauCeti.SmoothTwoForm.isSmoothForm_areaForm`: the area form of a `C¹` map is continuous.
* `TauCeti.SmoothTwoForm.Compatible.integralTopForm_mpullback_le_area`: `∫_C u^* form ≤ Area_g(u)`.
* `TauCeti.SmoothTwoForm.Tames.area_le_energy`: `Area_g(u) ≤ E(u)`.
* `TauCeti.SmoothTwoForm.Compatible.energy_eq_area_and_area_eq_iff`: both inequalities are
  equalities exactly for pseudoholomorphic maps.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.2 (the energy identity of Lemma 2.2.1, and energy
  and area of a map from a Riemann surface).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C]
  [ChartedSpace H' C] [IsManifold I' ∞ C]

/-! ### The wedge norm of two tangent vectors -/

section WedgeNorm

variable {form : SmoothTwoForm I X} {J : SmoothAlmostComplexStructure I X} {x : X}

/-- The norm `|v ∧ w|_g` of the wedge of two tangent vectors at `x`, for the symmetrization
`g(v, w) = ½ (form(v, J w) + form(w, J v))` of `form(·, J ·)`: the square root of the Gram
determinant `g(v, v) g(w, w) - g(v, w)²`. When `g` is positive definite this is the `g`-area of
the parallelogram spanned by `v` and `w`. -/
def wedgeNorm (form : SmoothTwoForm I X) (J : SmoothAlmostComplexStructure I X) (x : X)
    (v w : TangentSpace I x) : ℝ :=
  √(form.eval₂ x v (J x v) * form.eval₂ x w (J x w) -
    (2⁻¹ * (form.eval₂ x v (J x w) + form.eval₂ x w (J x v))) ^ 2)

/-- The wedge norm is the square root of the Gram determinant of the symmetrized metric. -/
theorem wedgeNorm_def (v w : TangentSpace I x) :
    form.wedgeNorm J x v w = √(form.eval₂ x v (J x v) * form.eval₂ x w (J x w) -
      (2⁻¹ * (form.eval₂ x v (J x w) + form.eval₂ x w (J x v))) ^ 2) :=
  (rfl)

/-- The wedge norm is nonnegative. -/
theorem wedgeNorm_nonneg (v w : TangentSpace I x) : 0 ≤ form.wedgeNorm J x v w :=
  Real.sqrt_nonneg _

/-- The wedge of the zero vector with any vector has norm zero. -/
@[simp]
theorem wedgeNorm_zero_left (w : TangentSpace I x) : form.wedgeNorm J x 0 w = 0 := by
  simp only [wedgeNorm_def, SmoothBundleForm.eval₂_zero_left, SmoothBundleForm.eval₂_zero_right,
    map_zero]
  norm_num

/-- The wedge of any vector with the zero vector has norm zero. -/
@[simp]
theorem wedgeNorm_zero_right (v : TangentSpace I x) : form.wedgeNorm J x v 0 = 0 := by
  simp only [wedgeNorm_def, SmoothBundleForm.eval₂_zero_left, SmoothBundleForm.eval₂_zero_right,
    map_zero]
  norm_num

/-- **Rotating a pair in its plane.** Replacing `(v, w)` by `(a v + b w, a w - b v)` multiplies the
wedge norm by `a² + b²`, the determinant of the change of pair. -/
theorem wedgeNorm_smul_add_smul_smul_sub_smul (a b : ℝ) (v w : TangentSpace I x) :
    form.wedgeNorm J x (a • v + b • w) (a • w - b • v) =
      (a ^ 2 + b ^ 2) * form.wedgeNorm J x v w := by
  have key : form.eval₂ x (a • v + b • w) (J x (a • v + b • w)) *
        form.eval₂ x (a • w - b • v) (J x (a • w - b • v)) -
      (2⁻¹ * (form.eval₂ x (a • v + b • w) (J x (a • w - b • v)) +
        form.eval₂ x (a • w - b • v) (J x (a • v + b • w)))) ^ 2 =
      (a ^ 2 + b ^ 2) ^ 2 * (form.eval₂ x v (J x v) * form.eval₂ x w (J x w) -
        (2⁻¹ * (form.eval₂ x v (J x w) + form.eval₂ x w (J x v))) ^ 2) := by
    simp only [← SmoothForm.bilinFormAt_apply, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [wedgeNorm_def, key, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    wedgeNorm_def]

/-- For a `J`-invariant form, `form(w, J v) = form(v, J w)`: the bilinear form `form(·, J ·)` is
symmetric, so it is its own symmetrization. -/
theorem Invariant.eval₂_apply_comm (h : form.Invariant J) (v w : TangentSpace I x) :
    form.eval₂ x w (J x v) = form.eval₂ x v (J x w) := by
  rw [← h.apply x w (J x v), J.apply_apply]
  simp only [← SmoothForm.bilinFormAt_apply, map_neg]
  rw [LinearMap.IsAlt.neg (SmoothForm.isAlt_bilinFormAt form x)]

/-- For a compatible pair the wedge norm is the linear wedge norm
`TauCeti.SymplecticForm.wedgeNorm` of the tangent space at `x`. -/
theorem Compatible.wedgeNorm_eq (h : form.Compatible J) (v w : TangentSpace I x) :
    form.wedgeNorm J x v w =
      (h.isNondegenerate.symplecticFormAt x).wedgeNorm (J.almostComplexStructureAt x) v w := by
  rw [wedgeNorm_def, SymplecticForm.wedgeNorm_def, h.invariant.eval₂_apply_comm v w]
  simp only [SymplecticForm.associatedBilinForm_apply, IsNondegenerate.symplecticFormAt_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  ring_nf

/-- **Area is at most energy, pointwise.** If `form` tames `J`, twice the wedge norm of `v` and
`w` is at most `|v|² + |w|²`. -/
theorem Tames.two_mul_wedgeNorm_le (h : form.Tames J) (v w : TangentSpace I x) :
    2 * form.wedgeNorm J x v w ≤ form.eval₂ x v (J x v) + form.eval₂ x w (J x w) := by
  have hv := h.eval₂_nonneg x v
  have hw := h.eval₂_nonneg x w
  rw [wedgeNorm_def, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg (form.eval₂ x v (J x v) - form.eval₂ x w (J x w)),
    sq_nonneg (2⁻¹ * (form.eval₂ x v (J x w) + form.eval₂ x w (J x v)))]

/-- The real arithmetic behind the equality case of `2 |v ∧ w|_g ≤ |v|² + |w|²`: for `p, q ≥ 0`,
`2 √(p q - (r / 2)²) = p + q` exactly when `p = q` and `r = 0`, provided `r` vanishes with `p`. -/
private theorem two_mul_sqrt_eq_add_iff {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : p = 0 → r = 0) :
    2 * √(p * q - (2⁻¹ * r) ^ 2) = p + q ↔ p = q ∧ r = 0 := by
  constructor
  · intro heq
    -- A negative Gram determinant would force `p + q = 0`, hence `r = 0` and a determinant `0`.
    have hG : 0 ≤ p * q - (2⁻¹ * r) ^ 2 := by
      by_contra hneg
      rw [Real.sqrt_eq_zero'.2 (le_of_not_ge hneg), mul_zero] at heq
      have hp0 : p = 0 := by linarith
      rw [hp0, hr hp0] at hneg
      norm_num at hneg
    have h4 : (2 * √(p * q - (2⁻¹ * r) ^ 2)) ^ 2 = 4 * (p * q - (2⁻¹ * r) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hG]
      norm_num
    rw [heq] at h4
    refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (p - q), sq_nonneg r]
  · rintro ⟨rfl, rfl⟩
    rw [show p * p - (2⁻¹ * 0 : ℝ) ^ 2 = p * p by ring, Real.sqrt_mul_self hp]
    ring

/-- The equality case of `2 |v ∧ w|_g ≤ |v|² + |w|²` under tameness: it holds exactly when `v`
and `w` have the same length and are orthogonal for the symmetrized metric. -/
theorem Tames.two_mul_wedgeNorm_eq_iff (h : form.Tames J) (v w : TangentSpace I x) :
    2 * form.wedgeNorm J x v w = form.eval₂ x v (J x v) + form.eval₂ x w (J x w) ↔
      form.eval₂ x v (J x v) = form.eval₂ x w (J x w) ∧
        form.eval₂ x v (J x w) + form.eval₂ x w (J x v) = 0 := by
  rw [wedgeNorm_def]
  refine two_mul_sqrt_eq_add_iff (h.eval₂_nonneg x v) (h.eval₂_nonneg x w) fun hp ↦ ?_
  -- A vector of length zero for a taming form vanishes.
  obtain rfl : v = 0 := by
    by_contra hv
    exact (tames_iff.1 h x v hv).ne' hp
  simp only [SmoothBundleForm.eval₂_zero_left, map_zero, SmoothBundleForm.eval₂_zero_right,
    add_zero]

/-- **The Wirtinger inequality.** For a compatible pair, `form(v, w) ≤ |v ∧ w|_g`. -/
theorem Compatible.eval₂_le_wedgeNorm (h : form.Compatible J) (v w : TangentSpace I x) :
    form.eval₂ x v w ≤ form.wedgeNorm J x v w := by
  simpa [h.wedgeNorm_eq] using (h.compatibleAt x).apply_le_wedgeNorm v w

/-- **The equality case of the Wirtinger inequality.** For a compatible pair,
`form(v, w) = |v ∧ w|_g` exactly when `v = 0` or `w = a v + b J v` with `b ≥ 0`. -/
theorem Compatible.eval₂_eq_wedgeNorm_iff (h : form.Compatible J) (v w : TangentSpace I x) :
    form.eval₂ x v w = form.wedgeNorm J x v w ↔
      v = 0 ∨ ∃ a b : ℝ, 0 ≤ b ∧ w = a • v + b • J x v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [SmoothBundleForm.eval₂_zero_left, wedgeNorm_zero_left, true_or]
  · simpa [hv, h.wedgeNorm_eq] using (h.compatibleAt x).apply_eq_wedgeNorm_iff hv w

end WedgeNorm

/-! ### The area form of a map from a surface -/

section AreaForm

variable {form : SmoothTwoForm I X} {J : SmoothAlmostComplexStructure I X}
  {j : SmoothAlmostComplexStructure I' C} {u : C → X}

/-- The **area form** of a map `u` from a surface `(C, j)` into `X`: the top form on `C` whose
value on every frame `(e, j e)` of a tangent plane is the wedge norm `|du e ∧ du (j e)|_g`
(`TauCeti.SmoothTwoForm.areaForm_apply_frame`). It is built from one frame `(e₀, j e₀)` at each
point as `|du e₀ ∧ du (j e₀)|_g · det_{(e₀, j e₀)}`; by
`TauCeti.SmoothTwoForm.wedgeNorm_smul_add_smul_smul_sub_smul` this does not depend on `e₀`. It is
`0` at points whose tangent space is not two-dimensional. -/
def areaForm (form : SmoothTwoForm I X) (J : SmoothAlmostComplexStructure I X)
    (j : SmoothAlmostComplexStructure I' C) (u : C → X) : RoughForm I' C ℝ 2 := fun c ↦
  if hc : finrank ℝ (TangentSpace I' c) = 2 then
    haveI := Module.finite_of_finrank_eq_succ hc
    have he : ∃ e : TangentSpace I' c, e ≠ 0 :=
      haveI := Module.nontrivial_of_finrank_eq_succ hc
      exists_ne 0
    form.wedgeNorm J (u c) (mfderiv I' I u c he.choose) (mfderiv I' I u c (j c he.choose)) •
      AlternatingMap.toContinuousAlternatingMap (j.complexFrame he.choose_spec hc).det
  else 0

/-- On a two-dimensional tangent plane, the area form is `|du e₀ ∧ du (j e₀)|_g · det_{(e₀, j e₀)}`
for some nonzero `e₀`. -/
private theorem exists_areaForm_apply_eq {c : C} (hc : finrank ℝ (TangentSpace I' c) = 2) :
    ∃ (e₀ : TangentSpace I' c) (he₀ : e₀ ≠ 0), ∀ v,
      form.areaForm J j u c v = form.wedgeNorm J (u c) (mfderiv I' I u c e₀)
        (mfderiv I' I u c (j c e₀)) * (j.complexFrame he₀ hc).det v := by
  have he : ∃ e : TangentSpace I' c, e ≠ 0 :=
    haveI := Module.nontrivial_of_finrank_eq_succ hc
    exists_ne 0
  refine ⟨he.choose, he.choose_spec, fun v ↦ ?_⟩
  simp only [areaForm, hc, ↓reduceDIte, _root_.smul_apply,
    AlternatingMap.coe_toContinuousAlternatingMap, smul_eq_mul]

/-- In the frame `(e₀, j e₀)`, a vector `e` with coordinates `(a, b)` and its rotation `j e` have
coordinates `(a, b)` and `(-b, a)`, so `det_{(e₀, j e₀)} (e, j e) = a² + b²`. -/
private theorem complexFrame_det_apply_frame {c : C} {e₀ : TangentSpace I' c} (he₀ : e₀ ≠ 0)
    (hc : finrank ℝ (TangentSpace I' c) = 2) (e : TangentSpace I' c) :
    e = (j.complexFrame he₀ hc).repr e 0 • e₀ + (j.complexFrame he₀ hc).repr e 1 • j c e₀ ∧
      j c e = (j.complexFrame he₀ hc).repr e 0 • j c e₀ -
        (j.complexFrame he₀ hc).repr e 1 • e₀ ∧
      (j.complexFrame he₀ hc).det ![e, j c e] =
        (j.complexFrame he₀ hc).repr e 0 ^ 2 + (j.complexFrame he₀ hc).repr e 1 ^ 2 := by
  set b₀ := j.complexFrame he₀ hc
  have hb₀ : ⇑b₀ = ![e₀, j c e₀] := j.coe_complexFrame he₀ hc
  have he : e = b₀.repr e 0 • e₀ + b₀.repr e 1 • j c e₀ := by
    simpa [Fin.sum_univ_two, hb₀] using (b₀.sum_repr e).symm
  have hje : j c e = b₀.repr e 0 • j c e₀ - b₀.repr e 1 • e₀ := by
    conv_lhs => rw [he]
    simp only [map_add, map_smul, j.apply_apply, smul_neg]
    abel
  refine ⟨he, hje, ?_⟩
  have hrepr : b₀.repr (j c e) = b₀.repr e 0 • Finsupp.single 1 1 -
      b₀.repr e 1 • Finsupp.single 0 1 := by
    rw [hje, show j c e₀ = b₀ 1 by simp [hb₀], show e₀ = b₀ 0 by simp [hb₀], map_sub, map_smul,
      map_smul, b₀.repr_self, b₀.repr_self]
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hrepr,
    Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply]
  norm_num
  ring

/-- **The area form on a frame.** On a two-dimensional tangent plane, the area form of `u` takes
the value `|du e ∧ du (j e)|_g` on every frame `(e, j e)`. -/
theorem areaForm_apply_frame {c : C} (hc : finrank ℝ (TangentSpace I' c) = 2)
    (e : TangentSpace I' c) :
    form.areaForm J j u c ![e, j c e] =
      form.wedgeNorm J (u c) (mfderiv I' I u c e) (mfderiv I' I u c (j c e)) := by
  obtain ⟨e₀, he₀, h⟩ := exists_areaForm_apply_eq (form := form) (J := J) (u := u) hc
  obtain ⟨he, hje, hdet⟩ := complexFrame_det_apply_frame (j := j) he₀ hc e
  rw [h, hdet]
  set a := (j.complexFrame he₀ hc).repr e 0
  set b := (j.complexFrame he₀ hc).repr e 1
  have hdu : mfderiv I' I u c e = a • mfderiv I' I u c e₀ + b • mfderiv I' I u c (j c e₀) := by
    conv_lhs => rw [he]
    rw [map_add, map_smul, map_smul]
  have hdju : mfderiv I' I u c (j c e) =
      a • mfderiv I' I u c (j c e₀) - b • mfderiv I' I u c e₀ := by
    rw [hje, map_sub, map_smul, map_smul]
  rw [hdu, hdju, wedgeNorm_smul_add_smul_smul_sub_smul, mul_comm]

/-- On a two-dimensional tangent plane, a top form is determined by its values on the frames
`(e, j e)`; so the area form is the unique top form with values `|du e ∧ du (j e)|_g` there. -/
theorem areaForm_apply_eq_iff {c : C} (hc : finrank ℝ (TangentSpace I' c) = 2)
    (η : TangentSpace I' c [⋀^Fin 2]→L[ℝ] ℝ) :
    form.areaForm J j u c = η ↔
      ∀ e, η ![e, j c e] =
        form.wedgeNorm J (u c) (mfderiv I' I u c e) (mfderiv I' I u c (j c e)) := by
  refine ⟨fun h e ↦ h ▸ areaForm_apply_frame hc e, fun h ↦ ?_⟩
  have := Module.nontrivial_of_finrank_eq_succ hc
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : TangentSpace I' c)
  -- Two top forms agreeing on the frame `(e₀, j e₀)` agree.
  set b₀ := j.complexFrame he₀ hc
  have hb₀ : ⇑b₀ = ![e₀, j c e₀] := j.coe_complexFrame he₀ hc
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [(form.areaForm J j u c).toAlternatingMap.eq_smul_basis_det b₀,
    η.toAlternatingMap.eq_smul_basis_det b₀]
  simp [hb₀, areaForm_apply_frame hc, h]

/-- In a trivialization of the tangent bundle of a surface, the area form is computed through any
coordinate vector `a` whose field `W` does not vanish: for a basis `bE` of the model plane with
`bE 0 = a`, and `κ` the coordinates of `j W`, its value on the coordinate fields of `v` is
`|du W ∧ du (j W)|_g / det_{bE} (a, κ) · det_{bE} v`. -/
private theorem areaForm_symmL_apply (h2 : finrank ℝ E' = 2)
    (bE : Basis (Fin 2) ℝ E') {x y : C}
    (hy : y ∈ (trivializationAt E' (TangentSpace I') x).baseSet) (v : Fin 2 → E') :
    bE.det ![bE 0, ((trivializationAt E' (TangentSpace I') x)
        ⟨y, j y ((trivializationAt E' (TangentSpace I') x).symmL ℝ y (bE 0))⟩).2] ≠ 0 ∧
      form.areaForm J j u y ((trivializationAt E' (TangentSpace I') x).symmL ℝ y ∘ v) =
        form.wedgeNorm J (u y)
            (mfderiv I' I u y ((trivializationAt E' (TangentSpace I') x).symmL ℝ y (bE 0)))
            (mfderiv I' I u y (j y ((trivializationAt E' (TangentSpace I') x).symmL ℝ y (bE 0)))) /
          bE.det ![bE 0, ((trivializationAt E' (TangentSpace I') x)
            ⟨y, j y ((trivializationAt E' (TangentSpace I') x).symmL ℝ y (bE 0))⟩).2] *
          bE.det v := by
  set T := trivializationAt E' (TangentSpace I') x
  set W := T.symmL ℝ y (bE 0)
  set κ := (T ⟨y, j y W⟩).2
  have hc : finrank ℝ (TangentSpace I' y) = 2 := h2
  have hWne : W ≠ 0 := fun h0 ↦ bE.ne_zero 0 <| by
    rw [← T.continuousLinearMapAt_symmL (R := ℝ) hy (bE 0)]
    exact (congrArg (T.continuousLinearMapAt ℝ y) h0).trans (map_zero _)
  have hκ : T.symmL ℝ y κ = j y W := by
    rw [T.symmL_apply hy, T.symm_apply_apply_mk hy]
  have hpair (f : TangentSpace I' y [⋀^Fin 2]→ₗ[ℝ] ℝ) (z : Fin 2 → E') :
      f.compLinearMap (T.symmL ℝ y : E' →ₗ[ℝ] TangentSpace I' y) z = f (T.symmL ℝ y ∘ z) :=
    AlternatingMap.compLinearMap_apply _ _ _
  have hfr : (T.symmL ℝ y : E' → TangentSpace I' y) ∘ ![bE 0, κ] = ![W, j y W] := by
    ext i
    fin_cases i
    · rfl
    · exact hκ
  -- Every alternating form on the model plane is its value on `bE` times `det_{bE}`.
  have hdet (f : TangentSpace I' y [⋀^Fin 2]→ₗ[ℝ] ℝ) (z : Fin 2 → E') :
      f (T.symmL ℝ y ∘ z) = f (T.symmL ℝ y ∘ bE) * bE.det z := by
    have h := congrArg (fun g ↦ g z)
      ((f.compLinearMap (T.symmL ℝ y : E' →ₗ[ℝ] TangentSpace I' y)).eq_smul_basis_det bE)
    simpa only [_root_.smul_apply, smul_eq_mul, hpair] using h
  -- The frame `(W, j W)` has determinant `1` in itself, so `det_{bE} (bE 0, κ) ≠ 0`.
  have hδ : bE.det ![bE 0, κ] ≠ 0 := by
    intro h0
    have h1 := hdet (j.complexFrame hWne hc).det ![bE 0, κ]
    rw [hfr, h0, mul_zero, show ![W, j y W] = ⇑(j.complexFrame hWne hc) from
      (j.coe_complexFrame hWne hc).symm, Basis.det_self] at h1
    exact one_ne_zero h1
  refine ⟨hδ, ?_⟩
  have hframe := hdet (form.areaForm J j u y).toAlternatingMap ![bE 0, κ]
  rw [ContinuousAlternatingMap.coe_toAlternatingMap, hfr, areaForm_apply_frame hc] at hframe
  rw [show form.areaForm J j u y (T.symmL ℝ y ∘ v) =
      (form.areaForm J j u y).toAlternatingMap (T.symmL ℝ y ∘ v) from rfl, hdet, hframe,
    mul_div_cancel_right₀ _ hδ]
  rfl

/-- Along a `C¹` map `u`, the wedge norm `|du P ∧ du Q|_g` of the images of two tangent fields
continuous at `x` is continuous at `x`. -/
private theorem contMDiffAt_wedgeNorm_mfderiv (hu : ContMDiff I' I 1 u) {x : C}
    {P Q : ∀ y, TangentSpace I' y}
    (hP : ContMDiffAt I' I'.tangent 0 (fun y ↦ (⟨y, P y⟩ : TangentBundle I' C)) x)
    (hQ : ContMDiffAt I' I'.tangent 0 (fun y ↦ (⟨y, Q y⟩ : TangentBundle I' C)) x) :
    ContMDiffAt I' 𝓘(ℝ) 0
      (fun y ↦ form.wedgeNorm J (u y) (mfderiv I' I u y (P y)) (mfderiv I' I u y (Q y))) x := by
  -- The images of tangent fields under `du`, the images of those under `J`, and the scalar values
  -- of `form` on them are continuous at `x`.
  have hdu {W : ∀ y, TangentSpace I' y}
      (hW : ContMDiffAt I' I'.tangent 0 (fun y ↦ (⟨y, W y⟩ : TangentBundle I' C)) x) :
      ContMDiffAt I' I.tangent 0
        (fun y ↦ (⟨u y, mfderiv I' I u y (W y)⟩ : TangentBundle I X)) x :=
    (hu.contMDiff_tangentMap (by simp)).contMDiffAt.comp x hW
  have hJdu {W : ∀ y, TangentSpace I' y}
      (hW : ContMDiffAt I' I'.tangent 0 (fun y ↦ (⟨y, W y⟩ : TangentBundle I' C)) x) :
      ContMDiffAt I' I.tangent 0
        (fun y ↦ (⟨u y, J (u y) (mfderiv I' I u y (W y))⟩ : TangentBundle I X)) x :=
    (((J.toEndomorphism.contMDiff (u x)).of_le (by simp)).comp x
      ((contMDiff_proj (TangentSpace I)).contMDiffAt.comp x (hdu hW))).clm_bundle_apply (hdu hW)
  have heval {P Q : ∀ y, TangentSpace I (u y)}
      (hP : ContMDiffAt I' I.tangent 0 (fun y ↦ (⟨u y, P y⟩ : TangentBundle I X)) x)
      (hQ : ContMDiffAt I' I.tangent 0 (fun y ↦ (⟨u y, Q y⟩ : TangentBundle I X)) x) :
      ContMDiffAt I' 𝓘(ℝ) 0 (fun y ↦ SmoothBundleForm.eval₂ form (u y) (P y) (Q y)) x :=
    (Bundle.Trivial.contMDiffAt_mk_iff.1 (SmoothBundleForm.contMDiffAt_eval₂ form hP hQ)).2
  simp only [wedgeNorm_def]
  exact (contMDiff_zero_iff.2 Real.continuous_sqrt).contMDiffAt.comp x
    (((heval (hdu hP) (hJdu hP)).mul (heval (hdu hQ) (hJdu hQ))).sub
      ((contMDiffAt_const.mul ((heval (hdu hP) (hJdu hQ)).add
        (heval (hdu hQ) (hJdu hP)))).pow 2))

/-- **Continuity of the area form.** The area form of a `C¹` map from a surface is continuous. -/
theorem isSmoothForm_areaForm [FiniteDimensional ℝ E'] (hu : ContMDiff I' I 1 u) :
    IsSmoothForm I' 0 (form.areaForm J j u) := by
  by_cases h2 : finrank ℝ E' = 2
  swap
  · -- Without two-dimensional tangent planes the area form vanishes.
    convert IsSmoothForm.zero (I := I') (M := C) (F := ℝ) (k := 2) 0
    funext c
    simp only [areaForm, Pi.zero_apply]
    split_ifs with hc
    · exact absurd hc h2
    · rfl
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  set T := trivializationAt E' (TangentSpace I') x
  set bE := Module.finBasisOfFinrankEq ℝ E' h2
  -- The coordinate field of `bE 0` and its image under `j` are continuous at `x`.
  have hV : ContMDiffAt I' I'.tangent 0
      (fun y ↦ (⟨y, T.symmL ℝ y (bE 0)⟩ : TangentBundle I' C)) x :=
    (T.contMDiffAt_symmL (n := 0)
      (mem_baseSet_trivializationAt E' (TangentSpace I') x)).clm_bundle_apply
      (by rw [Bundle.contMDiffAt_section_iff]; exact contMDiffAt_const)
  have hjV : ContMDiffAt I' I'.tangent 0
      (fun y ↦ (⟨y, j y (T.symmL ℝ y (bE 0))⟩ : TangentBundle I' C)) x :=
    ((j.toEndomorphism.contMDiff x).of_le (by simp)).clm_bundle_apply hV
  have hw := contMDiffAt_wedgeNorm_mfderiv (form := form) (J := J) hu hV hjV
  -- The determinant `det_{bE} (bE 0, κ)`, with `κ` the coordinates of `j W`.
  have hδ : ContMDiffAt I' 𝓘(ℝ) 0
      (fun y ↦ bE.det ![bE 0, (T ⟨y, j y (T.symmL ℝ y (bE 0))⟩).2]) x := by
    have hvec : Continuous fun z : E' ↦ ![bE 0, z] := by fun_prop
    have hcont : Continuous fun z : E' ↦ bE.det ![bE 0, z] := by
      simpa [Function.comp_def] using
        (map_continuous (AlternatingMap.toContinuousAlternatingMap bE.det)).comp hvec
    exact (contMDiff_zero_iff.2 hcont).contMDiffAt.comp x
      ((Bundle.contMDiffAt_section_iff x).1 hjV)
  have hx : x ∈ T.baseSet := mem_baseSet_trivializationAt E' (TangentSpace I') x
  have hδx := (areaForm_symmL_apply (form := form) (J := J) (j := j) (u := u) h2 bE hx v).1
  refine ((hw.div₀ hδ hδx).mul (contMDiffAt_const (c := bE.det v))).congr_of_eventuallyEq ?_
  filter_upwards [T.open_baseSet.mem_nhds hx] with y hy
  exact (areaForm_symmL_apply h2 bE hy v).2

/-! ### Comparison with the energy form and the pulled-back form on frames -/

/-- **Area is at most energy, on frames.** If `form` tames `J`, the area form of `u` is at most its
energy form on every frame `(e, j e)`. -/
theorem Tames.areaForm_apply_frame_le_energyForm_apply_frame (htame : form.Tames J) {c : C}
    (hc : finrank ℝ (TangentSpace I' c) = 2) (e : TangentSpace I' c) :
    form.areaForm J j u c ![e, j c e] ≤ form.energyForm J j u c ![e, j c e] := by
  rw [areaForm_apply_frame hc, energyForm_apply_frame]
  linarith [htame.two_mul_wedgeNorm_le (mfderiv I' I u c e) (mfderiv I' I u c (j c e))]

/-- The area form and the energy form agree on a frame `(e, j e)` exactly when `du` is conformal
there: `du e` and `du (j e)` have the same length and are orthogonal for the symmetrized
metric. -/
theorem Tames.areaForm_apply_frame_eq_energyForm_apply_frame_iff (htame : form.Tames J) {c : C}
    (hc : finrank ℝ (TangentSpace I' c) = 2) (e : TangentSpace I' c) :
    form.areaForm J j u c ![e, j c e] = form.energyForm J j u c ![e, j c e] ↔
      form.eval₂ (u c) (mfderiv I' I u c e) (J (u c) (mfderiv I' I u c e)) =
          form.eval₂ (u c) (mfderiv I' I u c (j c e)) (J (u c) (mfderiv I' I u c (j c e))) ∧
        form.eval₂ (u c) (mfderiv I' I u c e) (J (u c) (mfderiv I' I u c (j c e))) +
          form.eval₂ (u c) (mfderiv I' I u c (j c e)) (J (u c) (mfderiv I' I u c e)) = 0 := by
  rw [areaForm_apply_frame hc, energyForm_apply_frame, ← htame.two_mul_wedgeNorm_eq_iff]
  constructor <;> intro h <;> linarith

/-- **The Wirtinger inequality, on frames.** For a compatible pair, the pulled-back form `u^* form`
is at most the area form on every frame `(e, j e)`. -/
theorem Compatible.mpullback_apply_frame_le_areaForm_apply_frame (hcompat : form.Compatible J)
    {c : C} (hc : finrank ℝ (TangentSpace I' c) = 2) (e : TangentSpace I' c) :
    mpullback I' I u form.val c ![e, j c e] ≤ form.areaForm J j u c ![e, j c e] := by
  rw [mpullback_apply_pair, ← SmoothBundleForm.eval₂_apply, areaForm_apply_frame hc]
  exact hcompat.eval₂_le_wedgeNorm _ _

/-- The equality case of the Wirtinger inequality on a frame `(e, j e)`: `u^* form` and the area
form agree there exactly when `du e = 0` or `du (j e) = a du e + b J du e` with `b ≥ 0`, that is,
when `du` has rank at most one or carries the frame onto a positively oriented `J`-complex
line. -/
theorem Compatible.mpullback_apply_frame_eq_areaForm_apply_frame_iff
    (hcompat : form.Compatible J) {c : C} (hc : finrank ℝ (TangentSpace I' c) = 2)
    (e : TangentSpace I' c) :
    mpullback I' I u form.val c ![e, j c e] = form.areaForm J j u c ![e, j c e] ↔
      mfderiv I' I u c e = 0 ∨ ∃ a b : ℝ, 0 ≤ b ∧
        mfderiv I' I u c (j c e) = a • mfderiv I' I u c e + b • J (u c) (mfderiv I' I u c e) := by
  rw [mpullback_apply_pair, ← SmoothBundleForm.eval₂_apply, areaForm_apply_frame hc]
  exact hcompat.eval₂_eq_wedgeNorm_iff _ _

end AreaForm

/-! ### The metric area of a map from an oriented surface -/

section Area

variable [FiniteDimensional ℝ E'] {form : SmoothTwoForm I X} {J : SmoothAlmostComplexStructure I X}
  {j : SmoothAlmostComplexStructure I' C} {o : Manifold.Orientation I' C (Fin 2)} {u : C → X}

/-- The **metric area** of a map `u` from an oriented surface `(C, j)` into `X`: the integral of
its area form `TauCeti.SmoothTwoForm.areaForm` against the orientation `o`. As for every top-form
integral, it is `0` when the area form is not integrable; for a `C¹` map from a compact surface
the area form is continuous, hence integrable. -/
def area (form : SmoothTwoForm I X) (J : SmoothAlmostComplexStructure I X)
    (j : SmoothAlmostComplexStructure I' C) (o : Manifold.Orientation I' C (Fin 2)) (u : C → X) :
    ℝ :=
  integralTopForm o (form.areaForm J j u)

/-- Unfolding the metric area into the integral of the area form. -/
theorem area_def : form.area J j o u = integralTopForm o (form.areaForm J j u) :=
  (rfl)

/-- **Nonnegativity of area.** The metric area of every map from a surface oriented so that the
frames `(e, j e)` are positive is nonnegative. -/
theorem area_nonneg
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c) :
    0 ≤ form.area J j o u :=
  integralTopForm_nonneg o fun c b hb ↦ j.apply_basis_nonneg_of_forall_nonneg (ho c)
    (fun e ↦ by
      rw [areaForm_apply_frame (by simpa using o.finrank_tangentSpace_eq c) e]
      exact wedgeNorm_nonneg _ _) b hb

omit [FiniteDimensional ℝ E'] in
/-- The pullback `u^* form` along a `C¹` map is continuous. -/
private theorem isSmoothForm_mpullback (hu : ContMDiff I' I 1 u) :
    IsSmoothForm I' 0 (mpullback I' I u form.val) :=
  ((SmoothForm.isSmoothForm form).of_le (by simp)).mpullback (by simpa using hu)

section Compact

variable [CompactSpace C]

/-- **Area is at most energy.** If `form` tames `J`, the metric area of a `C¹` map from a compact
surface, oriented so that the frames `(e, j e)` are positive, is at most its energy. -/
theorem Tames.area_le_energy (htame : form.Tames J)
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hu : ContMDiff I' I 1 u) :
    form.area J j o u ≤ form.energy J j o u := by
  rw [area_def, energy_def]
  exact j.integralTopForm_le_of_forall_le ho (isSmoothForm_areaForm hu)
    (isSmoothForm_energyForm hu le_rfl) fun c ↦
      htame.areaForm_apply_frame_le_energyForm_apply_frame
        (by simpa using o.finrank_tangentSpace_eq c)

/-- **The equality case of area and energy.** If `form` tames `J`, a `C¹` map from a compact
surface, oriented so that the frames `(e, j e)` are positive, has area equal to its energy exactly
when `du` is conformal on every frame `(e, j e)`: `du e` and `du (j e)` have the same length and are
orthogonal for the symmetrized metric. -/
theorem Tames.area_eq_energy_iff (htame : form.Tames J)
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hu : ContMDiff I' I 1 u) :
    form.area J j o u = form.energy J j o u ↔ ∀ c e,
      form.eval₂ (u c) (mfderiv I' I u c e) (J (u c) (mfderiv I' I u c e)) =
          form.eval₂ (u c) (mfderiv I' I u c (j c e)) (J (u c) (mfderiv I' I u c (j c e))) ∧
        form.eval₂ (u c) (mfderiv I' I u c e) (J (u c) (mfderiv I' I u c (j c e))) +
          form.eval₂ (u c) (mfderiv I' I u c (j c e)) (J (u c) (mfderiv I' I u c e)) = 0 := by
  have hc (c : C) : finrank ℝ (TangentSpace I' c) = 2 := by
    simpa using o.finrank_tangentSpace_eq c
  rw [area_def, energy_def, j.integralTopForm_eq_iff_of_forall_le ho (isSmoothForm_areaForm hu)
    (isSmoothForm_energyForm hu le_rfl)
    fun c ↦ htame.areaForm_apply_frame_le_energyForm_apply_frame (hc c)]
  exact forall_congr' fun c ↦ forall_congr' fun e ↦
    htame.areaForm_apply_frame_eq_energyForm_apply_frame_iff (hc c) e

/-- **The Wirtinger inequality for metric area.** For a compatible pair, the symplectic area
`∫_C u^* form` of a `C¹` map from a compact surface, oriented so that the frames `(e, j e)` are
positive, is at most its metric area. -/
theorem Compatible.integralTopForm_mpullback_le_area (hcompat : form.Compatible J)
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hu : ContMDiff I' I 1 u) :
    integralTopForm o (mpullback I' I u form.val) ≤ form.area J j o u := by
  rw [area_def]
  exact j.integralTopForm_le_of_forall_le ho (isSmoothForm_mpullback hu) (isSmoothForm_areaForm hu)
    fun c ↦ hcompat.mpullback_apply_frame_le_areaForm_apply_frame
      (by simpa using o.finrank_tangentSpace_eq c)

/-- **The equality case of the Wirtinger inequality for metric area.** For a compatible pair, a
`C¹` map from a compact surface, oriented so that the frames `(e, j e)` are positive, has symplectic
area equal to its metric area exactly when on every frame `(e, j e)` either `du e = 0` or
`du (j e) = a du e + b J du e` with `b ≥ 0`: wherever `du` has rank two, its image plane is a
`J`-complex line with its complex orientation. -/
theorem Compatible.integralTopForm_mpullback_eq_area_iff (hcompat : form.Compatible J)
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hu : ContMDiff I' I 1 u) :
    integralTopForm o (mpullback I' I u form.val) = form.area J j o u ↔ ∀ c e,
      mfderiv I' I u c e = 0 ∨ ∃ a b : ℝ, 0 ≤ b ∧
        mfderiv I' I u c (j c e) = a • mfderiv I' I u c e + b • J (u c) (mfderiv I' I u c e) := by
  have hc (c : C) : finrank ℝ (TangentSpace I' c) = 2 := by
    simpa using o.finrank_tangentSpace_eq c
  rw [area_def, j.integralTopForm_eq_iff_of_forall_le ho (isSmoothForm_mpullback hu)
    (isSmoothForm_areaForm hu)
    fun c ↦ hcompat.mpullback_apply_frame_le_areaForm_apply_frame (hc c)]
  exact forall_congr' fun c ↦ forall_congr' fun e ↦
    hcompat.mpullback_apply_frame_eq_areaForm_apply_frame_iff (hc c) e

/-- **Equality throughout exactly for pseudoholomorphic maps.** For a compatible pair, a `C¹` map
from a compact surface, oriented so that the frames `(e, j e)` are positive, satisfies
`E(u) = Area_g(u) = ∫_C u^* form` exactly when it is pseudoholomorphic. -/
theorem Compatible.energy_eq_area_and_area_eq_iff (hcompat : form.Compatible J)
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hu : ContMDiff I' I 1 u) :
    (form.energy J j o u = form.area J j o u ∧
        form.area J j o u = integralTopForm o (mpullback I' I u form.val)) ↔
      ∀ c, IsPseudoholomorphicAt j J u c := by
  rw [← hcompat.energy_eq_integralTopForm_mpullback_iff ho hu]
  refine ⟨fun h ↦ h.1.trans h.2, fun h ↦ ?_⟩
  have h₁ := hcompat.integralTopForm_mpullback_le_area ho hu
  have h₂ := hcompat.tames.area_le_energy ho hu
  exact ⟨by linarith, by linarith⟩

end Compact

end Area

end SmoothTwoForm

end TauCeti
