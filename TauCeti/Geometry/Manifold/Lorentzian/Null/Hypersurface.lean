/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Geometry.Manifold.Lorentzian.TimeOrientation
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.DefiningFunction
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.LinearAlgebra.BilinearForm.NullHyperplane
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Topology.VectorBundle.Smul

/-!
# Null hypersurfaces

Let `g` be a nondegenerate metric of any signature `(p, q)` and any class `C^k`, continuous metrics
included, on a finite-dimensional manifold `M`. A `C¹` immersion `F : S → M` of codimension one is
a *null hypersurface* when `g` is degenerate on the tangent image `dF_y(T_y S)` at every `y`. It is
equivalent that the normal line `dF_y(T_y S)^⊥` is contained in the tangent image, that it is
spanned by a null vector, and, where the image of `F` lies in a level of a function `u` with
`du ≠ 0`, that `g⁻¹(du, du) = 0`, written here as `g(grad u, grad u) = 0` for the metric gradient
`grad u = (du)^♯`.

A *null normal* of `F` is a continuous nowhere vanishing section `L` of the ambient tangent bundle
along `F` that is orthogonal to the tangent image. It is null and tangent to `F`, spans the radical
of the induced form, and is unique up to a continuous nowhere vanishing factor. The gradient of a
local defining function of `F` is a null normal, so null normals exist locally; a global one
exists only when the normal line is trivial. The form induced on the tangent image has inertia
indices `(p - 1, q - 1)`, and so has the nondegenerate form induced on its quotient by the null
line.

For a Lorentzian metric with a time orientation, a causal vector is orthogonal to no timelike
vector, so each normal line has a unique vector `L` with `g(L, T) = -1`, for a timelike vector
field `T` representing the time orientation. These vectors form a *global* future-directed null
normal. As it is unique, it is continuous because null normals exist locally; no paracompactness
of `S` is needed. Any two future-directed null normals differ by a positive continuous factor.

The manifolds `M` and `S` may have boundary and corners.

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.gradient`: the metric gradient of a function.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNullHypersurface`: null hypersurfaces.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNullNormalOn`: null normals on a subset of the
  source of an immersion.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isNullHypersurface_iff_orthogonal_le`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.isNullHypersurface_iff_exists_orthogonal_eq_span`
  and `TauCeti.Manifold.ContMDiffNondegenerateMetric.not_restrict_range_mfderiv_nondegenerate_iff`:
  the equivalent forms of the definition.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNullHypersurface.sigPos_sigNeg_restrict` and
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNullHypersurface.sigPos_sigNeg_lift_radical`:
  the indices `(p - 1, q - 1)` of the induced form and of its nondegenerate quotient.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNullHypersurface.exists_isNullNormalOn`: local
  existence of null normals.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNullNormalOn.isNull`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNullNormalOn.mem_range_mfderiv` and
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNullNormalOn.map_subtype_ker_restrict_eq_span`:
  a null normal is null, tangent, and spans the radical of the induced form.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNullNormalOn.exists_continuousOn_eq_smul`:
  uniqueness of null normals up to a continuous nowhere vanishing factor.
* `TauCeti.Manifold.LorentzianMetric.existsUnique_isNullNormalOn_apply_eq_neg_one` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.exists_isNullNormalOn_isFutureCausal`: the
  global future-directed null normal in a time-oriented Lorentzian manifold.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.exists_continuousOn_pos_eq_smul`:
  two future-directed null normals differ by a positive continuous factor.

## References

* G. J. Galloway, *Null geometry and the Einstein equations*, 2004, §3.
-/

public section

noncomputable section

open Bundle Function Module QuadraticMap Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] {k : ℕ∞ω}

namespace ContMDiffNondegenerateMetric

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)

/-! ### Pairing sections along a map -/

/-- Pairing two sections of the tangent bundle along a map `F`, continuous at a point within a set,
with a nondegenerate metric of any class gives a function continuous there. -/
theorem continuousWithinAt_apply_along {X : Type*} [TopologicalSpace X] {F : X → M}
    {Y Z : (y : X) → TangentSpace I (F y)} {s : Set X} {y : X}
    (hY : ContinuousWithinAt (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (Y y)) s y)
    (hZ : ContinuousWithinAt (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (Z y)) s y) :
    ContinuousWithinAt (fun y ↦ g (F y) (Y y) (Z y)) s y := by
  have hF : ContinuousWithinAt F s y :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp_continuousWithinAt hY
  have h := (Trivial.homeomorphProd M ℝ).continuous.continuousAt.comp_continuousWithinAt <|
    ContinuousWithinAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (E₃ := Trivial M ℝ)
      (g.contMDiff.continuous.continuousAt.comp_continuousWithinAt hF) hY hZ
  simpa only [Function.comp_def, Trivial.homeomorphProd_apply] using
    continuous_snd.continuousAt.comp_continuousWithinAt h

/-! ### The metric gradient -/

section Gradient

variable [FiniteDimensional ℝ E]

/-- The *metric gradient* of a function `u` for a nondegenerate metric `g`: the vector
`grad u = (du)^♯` with `g(grad u, v) = du(v)`. In terms of it, `g⁻¹(du, dw) = g(grad u, grad w)`. -/
def gradient (u : M → ℝ) (x : M) : TangentSpace I x :=
  g.sharp x (mvfderiv I u x : TangentSpace I x →ₗ[ℝ] ℝ)

/-- The metric gradient is the sharp of the differential. -/
theorem gradient_def (u : M → ℝ) (x : M) :
    g.gradient u x = g.sharp x (mvfderiv I u x : TangentSpace I x →ₗ[ℝ] ℝ) :=
  (rfl)

/-- Pairing with the metric gradient is the differential. -/
@[simp]
theorem apply_gradient_left (u : M → ℝ) (x : M) (v : TangentSpace I x) :
    g x (g.gradient u x) v = mvfderiv I u x v :=
  g.apply_sharp_apply x _ v

/-- Pairing with the metric gradient is the differential. -/
@[simp]
theorem apply_gradient_right (u : M → ℝ) (x : M) (v : TangentSpace I x) :
    g x v (g.gradient u x) = mvfderiv I u x v :=
  g.apply_apply_sharp x _ v

/-- The metric gradient is the only vector whose pairing is the differential. -/
theorem eq_gradient_iff {u : M → ℝ} {x : M} {v : TangentSpace I x} :
    v = g.gradient u x ↔ ∀ w, g x v w = mvfderiv I u x w :=
  g.eq_sharp_iff x v _

/-- The metric gradient vanishes exactly where the differential does. -/
@[simp]
theorem gradient_eq_zero_iff {u : M → ℝ} {x : M} : g.gradient u x = 0 ↔ mvfderiv I u x = 0 := by
  rw [gradient, map_eq_zero_iff _ (g.sharp x).injective]
  exact ContinuousLinearMap.coe_inj (g := 0)

/-- The metric gradient of a `C¹` function is continuous, whatever the regularity of the metric. -/
theorem continuousAt_gradient {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 1 u x) :
    ContinuousAt (fun x ↦ TotalSpace.mk' E (E := TangentSpace I) x (g.gradient u x)) x :=
  (g.contMDiffAt_sharp bot_le (ContMDiffAt.contMDiffAt_totalSpaceMk_mvfderiv (n := 0)
    (by simpa using hu))).continuousAt

end Gradient

/-! ### Null hypersurfaces -/

variable (J) in
/-- A **null hypersurface** of a nondegenerate metric `g` of any signature: a `C¹` immersion
`F : S → M` of codimension one such that `g` is degenerate on the tangent image `dF_y(T_y S)` at
every point `y`. -/
structure IsNullHypersurface (F : S → M) : Prop where
  /-- The map is a `C¹` immersion. -/
  isImmersion : Manifold.IsImmersion J I 1 F
  /-- The immersion has codimension one. -/
  finrank_add_one : finrank ℝ E' + 1 = finrank ℝ E
  /-- The metric is degenerate on each tangent image. -/
  not_nondegenerate (y : S) :
    ¬ ((g (F y)).toBilinForm.restrict (mfderiv J I F y).range).Nondegenerate

variable (J) in
/-- A **null normal** on `s` of a map `F : S → M`, usually a null hypersurface: a section `L` of
the ambient tangent bundle along `F` that is continuous on `s`, vanishes nowhere on `s` and is
orthogonal there to the tangent image of `F`. For a null hypersurface it is a null vector tangent
to `F`, see `IsNullNormalOn.isNull` and `IsNullNormalOn.mem_range_mfderiv`. -/
structure IsNullNormalOn (F : S → M) (L : (y : S) → TangentSpace I (F y)) (s : Set S) : Prop where
  /-- The section is continuous on `s`. -/
  continuousOn : ContinuousOn (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (L y)) s
  /-- The section vanishes nowhere on `s`. -/
  ne_zero : ∀ y ∈ s, L y ≠ 0
  /-- The section is orthogonal to the tangent image. -/
  apply_mfderiv : ∀ y ∈ s, ∀ v : TangentSpace J y, g (F y) (L y) (mfderiv J I F y v) = 0

variable {g} {F : S → M}

/-- A null normal on a set is one on every subset. -/
theorem IsNullNormalOn.mono {L : (y : S) → TangentSpace I (F y)} {s t : Set S}
    (hL : g.IsNullNormalOn J F L s) (hts : t ⊆ s) : g.IsNullNormalOn J F L t :=
  ⟨hL.continuousOn.mono hts, fun y hy ↦ hL.ne_zero y (hts hy),
    fun y hy ↦ hL.apply_mfderiv y (hts hy)⟩

/-- A null normal lies in the orthogonal complement of the tangent image. -/
theorem IsNullNormalOn.mem_orthogonal {L : (y : S) → TangentSpace I (F y)} {s : Set S}
    (hL : g.IsNullNormalOn J F L s) {y : S} (hy : y ∈ s) :
    L y ∈ (g (F y)).toBilinForm.orthogonal (mfderiv J I F y).range := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  rintro _ ⟨v, rfl⟩
  rw [ContinuousLinearMap.toBilinForm_apply, g.apply_comm]
  exact hL.apply_mfderiv y hy v

section FiniteDimensional

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The bilinear form of a metric at a point is reflexive. -/
private theorem isRefl (x : M) : (g x).toBilinForm.IsRefl :=
  (g.symm x).isRefl

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- The tangent image of a codimension-one immersion is a hyperplane. -/
private theorem finrank_range_mfderiv_add_one {y : S} (hinj : Injective (mfderiv J I F y))
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    finrank ℝ (mfderiv J I F y).range + 1 = finrank ℝ (TangentSpace I (F y)) := by
  rw [LinearMap.finrank_range_of_inj hinj, finrank_tangentSpace, finrank_tangentSpace, hdim]

/-- A codimension-one immersion is a null hypersurface exactly when each normal line is contained
in the tangent image. -/
theorem isNullHypersurface_iff_orthogonal_le (hF : Manifold.IsImmersion J I 1 F)
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    g.IsNullHypersurface J F ↔ ∀ y, (g (F y)).toBilinForm.orthogonal (mfderiv J I F y).range ≤
      (mfderiv J I F y).range := by
  have key (y : S) := LinearMap.BilinForm.not_restrict_nondegenerate_iff_orthogonal_le
    (g.nondegenerate (F y)) (isRefl (F y))
    (finrank_range_mfderiv_add_one (hF.mfderiv_injective one_ne_zero y) hdim)
  exact ⟨fun h y ↦ (key y).mp (h.not_nondegenerate y),
    fun h ↦ ⟨hF, hdim, fun y ↦ (key y).mpr (h y)⟩⟩

/-- A codimension-one immersion is a null hypersurface exactly when each normal line is spanned by
a null vector. -/
theorem isNullHypersurface_iff_exists_orthogonal_eq_span (hF : Manifold.IsImmersion J I 1 F)
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    g.IsNullHypersurface J F ↔ ∀ y, ∃ v, (g (F y)).toBilinForm.IsNull v ∧
      (g (F y)).toBilinForm.orthogonal (mfderiv J I F y).range = Submodule.span ℝ {v} := by
  have key (y : S) := LinearMap.BilinForm.not_restrict_nondegenerate_iff_exists_orthogonal_eq_span
    (g.nondegenerate (F y)) (isRefl (F y))
    (finrank_range_mfderiv_add_one (hF.mfderiv_injective one_ne_zero y) hdim)
  exact ⟨fun h y ↦ (key y).mp (h.not_nondegenerate y),
    fun h ↦ ⟨hF, hdim, fun y ↦ (key y).mpr (h y)⟩⟩

/-- **Nullity read off a defining function.** Let `F` have injective differential at `y` and
codimension one, and let `u` be constant along `F` near `y` with `du ≠ 0` at `F y`. Then `g` is
degenerate on the tangent image of `F` at `y` exactly when `g⁻¹(du, du) = g(grad u, grad u)`
vanishes at `F y`. -/
theorem not_restrict_range_mfderiv_nondegenerate_iff {y : S} {u : M → ℝ}
    (hinj : Injective (mfderiv J I F y)) (hdim : finrank ℝ E' + 1 = finrank ℝ E)
    (hu : ∀ᶠ z in 𝓝 y, u (F z) = u (F y)) (hdu : mvfderiv I u (F y) ≠ 0) :
    ¬ ((g (F y)).toBilinForm.restrict (mfderiv J I F y).range).Nondegenerate ↔
      g (F y) (g.gradient u (F y)) (g.gradient u (F y)) = 0 := by
  rw [(isRegularPoint_iff_mvfderiv_ne_zero.mpr hdu).range_mfderiv_eq_ker_mfderiv hu hinj
    (by simpa using hdim), ← ker_mvfderiv, not_iff_comm]
  have hξ : (mvfderiv I u (F y) : TangentSpace I (F y) →ₗ[ℝ] ℝ) ≠ 0 :=
    (ContinuousLinearMap.coe_inj (g := 0)).not.mpr hdu
  rw [LinearMap.BilinForm.restrict_ker_nondegenerate_iff (g.nondegenerate (F y)) (isRefl (F y)) hξ,
    ← flat_eq_toDual, flat_symm, ← gradient_def, ContinuousLinearMap.toBilinForm_apply]

namespace IsNullHypersurface

variable (hF : g.IsNullHypersurface J F)
include hF

/-- The tangent image of a null hypersurface contains the normal line. -/
theorem orthogonal_le (y : S) :
    (g (F y)).toBilinForm.orthogonal (mfderiv J I F y).range ≤ (mfderiv J I F y).range :=
  (isNullHypersurface_iff_orthogonal_le hF.isImmersion hF.finrank_add_one).mp hF y

/-- The normal line of a null hypersurface is spanned by a null vector. -/
theorem exists_orthogonal_eq_span (y : S) : ∃ v, (g (F y)).toBilinForm.IsNull v ∧
    (g (F y)).toBilinForm.orthogonal (mfderiv J I F y).range = Submodule.span ℝ {v} :=
  (isNullHypersurface_iff_exists_orthogonal_eq_span hF.isImmersion hF.finrank_add_one).mp hF y

/-- **The induced form of a null hypersurface** in signature `(p, q)` has inertia indices
`(p - 1, q - 1)`. -/
theorem sigPos_sigNeg_restrict (y : S) :
    sigPos ((g (F y)).toBilinForm.restrict (mfderiv J I F y).range).toQuadraticMap =
        (g.signature (F y)).1 - 1 ∧
      sigNeg ((g (F y)).toBilinForm.restrict (mfderiv J I F y).range).toQuadraticMap =
        (g.signature (F y)).2 - 1 := by
  rw [signature_fst, signature_snd]
  exact LinearMap.BilinForm.sigPos_sigNeg_restrict_of_not_nondegenerate (g.nondegenerate _)
    (g.symm _) (finrank_range_mfderiv_add_one (hF.isImmersion.mfderiv_injective one_ne_zero y)
      hF.finrank_add_one) (hF.not_nondegenerate y)

/-- **The screen form of a null hypersurface.** In signature `(p, q)`, the quotient of the induced
form by its radical, the null normal line, has inertia indices `(p - 1, q - 1)`. -/
theorem sigPos_sigNeg_lift_radical (y : S) :
    letI Q := ((g (F y)).toBilinForm.restrict (mfderiv J I F y).range).toQuadraticMap
    sigPos (Q.lift Q.radical le_rfl) = (g.signature (F y)).1 - 1 ∧
      sigNeg (Q.lift Q.radical le_rfl) = (g.signature (F y)).2 - 1 := by
  rw [QuadraticForm.sigPos_lift_radical, QuadraticForm.sigNeg_lift_radical]
  exact hF.sigPos_sigNeg_restrict y

omit [FiniteDimensional ℝ E] in
/-- A null hypersurface is continuous. -/
theorem continuous : Continuous F :=
  hF.isImmersion.contMDiff.continuous

/-- **Local existence of null normals.** Every point of a null hypersurface has an open
neighbourhood with a null normal, the gradient of a local defining function. -/
theorem exists_isNullNormalOn (y : S) :
    ∃ U, IsOpen U ∧ y ∈ U ∧ ∃ L : (z : S) → TangentSpace I (F z), g.IsNullNormalOn J F L U := by
  obtain ⟨U, hU, hyU, u, hu, hconst, hreg⟩ :=
    (hF.isImmersion.isImmersionAt y).exists_definingFunction (P := ℝ) one_ne_zero
      (by simpa using hF.finrank_add_one)
  refine ⟨U, hU, hyU, fun z ↦ g.gradient u (F z), fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz v ↦ ?_⟩
  · exact ((g.continuousAt_gradient (hu z hz)).comp (f := F)
      hF.continuous.continuousAt).continuousWithinAt
  · exact fun h ↦ isRegularPoint_iff_mvfderiv_ne_zero.mp (hreg z hz) (g.gradient_eq_zero_iff.mp h)
  · have h : mfderiv J I F z v ∈ (mvfderiv I u (F z)).ker := by
      rw [ker_mvfderiv]
      exact range_mfderiv_le_ker_mfderiv_of_eventually_eq (hconst z hz) ⟨v, rfl⟩
    rw [apply_gradient_left]
    exact h

end IsNullHypersurface

namespace IsNullNormalOn

variable {L L' : (y : S) → TangentSpace I (F y)} {s : Set S} {y : S}

/-- The normal line of a null hypersurface is spanned by any null normal. -/
theorem orthogonal_eq_span (hL : g.IsNullNormalOn J F L s) (hF : g.IsNullHypersurface J F)
    (hy : y ∈ s) :
    (g (F y)).toBilinForm.orthogonal (mfderiv J I F y).range = Submodule.span ℝ {L y} := by
  obtain ⟨v, -, hspan⟩ := hF.exists_orthogonal_eq_span y
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hL.mem_orthogonal hy)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hL.ne_zero y hy (by rw [← hc, zero_smul])
  rw [hspan, ← hc, Submodule.span_singleton_smul_eq hc0.isUnit]

/-- A null normal of a null hypersurface is tangent to it. -/
theorem mem_range_mfderiv (hL : g.IsNullNormalOn J F L s) (hF : g.IsNullHypersurface J F)
    (hy : y ∈ s) : L y ∈ (mfderiv J I F y).range :=
  hF.orthogonal_le y (hL.mem_orthogonal hy)

/-- A null normal of a null hypersurface is a null vector. -/
theorem isNull (hL : g.IsNullNormalOn J F L s) (hF : g.IsNullHypersurface J F) (hy : y ∈ s) :
    (g (F y)).toBilinForm.IsNull (L y) := by
  refine LinearMap.BilinForm.isNull_iff.mpr ⟨?_, hL.ne_zero y hy⟩
  obtain ⟨v, hv⟩ := hL.mem_range_mfderiv hF hy
  rw [ContinuousLinearMap.toBilinForm_apply]
  nth_rewrite 2 [← hv]
  exact hL.apply_mfderiv y hy v

/-- **The radical of the induced form** of a null hypersurface is the line of the null normal. -/
theorem map_subtype_ker_restrict_eq_span (hL : g.IsNullNormalOn J F L s)
    (hF : g.IsNullHypersurface J F) (hy : y ∈ s) :
    (LinearMap.ker ((g (F y)).toBilinForm.restrict (mfderiv J I F y).range)).map
      (mfderiv J I F y).range.subtype = Submodule.span ℝ {L y} := by
  rw [LinearMap.BilinForm.map_subtype_ker_restrict_eq_inf_orthogonal (isRefl (F y)),
    inf_eq_right.mpr (hF.orthogonal_le y), hL.orthogonal_eq_span hF hy]

/-- **Uniqueness of null normals.** Two null normals of a null hypersurface on a set differ there
by a continuous nowhere vanishing factor. -/
theorem exists_continuousOn_eq_smul (hL : g.IsNullNormalOn J F L s)
    (hL' : g.IsNullNormalOn J F L' s) (hF : g.IsNullHypersurface J F) :
    ∃ c : S → ℝ, ContinuousOn c s ∧ (∀ y ∈ s, c y ≠ 0) ∧ ∀ y ∈ s, L' y = c y • L y := by
  have hex (y : S) (hy : y ∈ s) : ∃ c : ℝ, c • L y = L' y :=
    Submodule.mem_span_singleton.mp (hL.orthogonal_eq_span hF hy ▸ hL'.mem_orthogonal hy)
  choose! c hc using hex
  refine ⟨c, fun y hy ↦ ?_, fun y hy h0 ↦ hL'.ne_zero y hy ?_, fun y hy ↦ (hc y hy).symm⟩
  · -- Read both sections in the trivialization `e` at `F y`, and pair them there with a covector
    -- `φ` that does not vanish on the first one: near `y`, `c` is the quotient of the pairings.
    set e := trivializationAt E (TangentSpace I : M → Type _) (F y)
    have hcoord {K : (z : S) → TangentSpace I (F z)} (hK : g.IsNullNormalOn J F K s) :
        ContinuousWithinAt (fun z ↦ (e ⟨F z, K z⟩).2) s y :=
      ((FiberBundle.continuousWithinAt_totalSpace E _).mp (hK.continuousOn y hy)).2
    have hlin (z : S) (hz : F z ∈ e.baseSet) (v : TangentSpace I (F z)) :
        (e ⟨F z, v⟩).2 = e.continuousLinearEquivAt ℝ (F z) hz v := rfl
    have hbase : ∀ᶠ z in 𝓝[s] y, F z ∈ e.baseSet :=
      hF.continuous.continuousAt.continuousWithinAt.eventually_mem
        (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ (F y)))
    have hy0 : (e ⟨F y, L y⟩).2 ≠ 0 := by
      rw [hlin y (mem_baseSet_trivializationAt E _ (F y))]
      exact (e.continuousLinearEquivAt ℝ (F y) _).map_ne_zero_iff.mpr (hL.ne_zero y hy)
    obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hy0
    have hφL := φ.continuous.continuousAt.comp_continuousWithinAt (hcoord hL)
    have hφL' := φ.continuous.continuousAt.comp_continuousWithinAt (hcoord hL')
    refine (hφL'.div hφL hφ).congr_of_eventuallyEq_of_mem ?_ hy
    filter_upwards [hbase, hφL.eventually_ne hφ, self_mem_nhdsWithin] with z hz hz0 hzs
    rw [Pi.div_apply, eq_div_iff hz0, comp_apply, comp_apply, ← hc z hzs, hlin z hz, hlin z hz,
      map_smul, map_smul, smul_eq_mul]
  · rw [← hc y hy, h0, zero_smul]

omit [FiniteDimensional ℝ E] in
/-- Rescaling a null normal by a continuous nowhere vanishing function gives a null normal. -/
theorem smul {c : S → ℝ} (hL : g.IsNullNormalOn J F L s) (hc : ContinuousOn c s)
    (hc0 : ∀ y ∈ s, c y ≠ 0) : g.IsNullNormalOn J F (fun y ↦ c y • L y) s :=
  ⟨(VectorBundle.continuous_smul ℝ E (TangentSpace I : M → Type _)).comp_continuousOn
      (hc.prodMk hL.continuousOn),
    fun y hy ↦ smul_ne_zero (hc0 y hy) (hL.ne_zero y hy), fun y hy v ↦ by
      rw [map_smul, smul_apply, hL.apply_mfderiv y hy v, smul_zero]⟩

end IsNullNormalOn

end FiniteDimensional

end ContMDiffNondegenerateMetric

/-! ### Future-directed null normals -/

namespace LorentzianMetric

variable [FiniteDimensional ℝ E] {g : LorentzianMetric I M k} {F : S → M}

/-- A null normal of a null hypersurface is nowhere orthogonal to a timelike vector field. -/
private theorem apply_timelike_ne_zero (hF : g.val.IsNullHypersurface J F)
    (T : g.TimelikeVectorField) {L : (y : S) → TangentSpace I (F y)} {s : Set S}
    (hL : g.val.IsNullNormalOn J F L s) {y : S} (hy : y ∈ s) : g (F y) (L y) (T (F y)) ≠ 0 := by
  rw [g.apply_comm]
  simpa using (g.isLorentzian (F y)).apply_ne_zero (T.isTimelike (F y))
    (by simpa using (hL.isNull hF hy).isCausal)

/-- **The normalized null normal.** In a Lorentzian manifold with a continuous timelike vector
field `T`, a null hypersurface has a unique global null normal `L` with `g(L, T) = -1`. -/
theorem existsUnique_isNullNormalOn_apply_eq_neg_one (hF : g.val.IsNullHypersurface J F)
    (T : g.TimelikeVectorField) :
    ∃! L : (y : S) → TangentSpace I (F y),
      g.val.IsNullNormalOn J F L univ ∧ ∀ y, g (F y) (L y) (T (F y)) = -1 := by
  choose U hU hyU N hN using hF.exists_isNullNormalOn
  -- The normalization of the local normal `N x` agrees at `y` for all `x` with `y ∈ U x`.
  let R (x y : S) : TangentSpace I (F y) := (-(g (F y) (N x y) (T (F y)))⁻¹) • N x y
  have hTF : Continuous fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (T (F y)) :=
    T.continuous.comp hF.continuous
  have hR (x : S) : g.val.IsNullNormalOn J F (R x) (U x) := by
    refine (hN x).smul (fun y hy ↦ ?_) fun y hy ↦
      neg_ne_zero.mpr (inv_ne_zero (apply_timelike_ne_zero hF T (hN x) hy))
    have h : ContinuousWithinAt (fun y ↦ g (F y) (N x y) (T (F y))) (U x) y := by
      simpa only [val_apply] using g.val.continuousWithinAt_apply_along
        ((hN x).continuousOn y hy) hTF.continuousWithinAt
    exact (h.inv₀ (apply_timelike_ne_zero hF T (hN x) hy)).neg
  have hR1 (x y : S) (hy : y ∈ U x) : g (F y) (R x y) (T (F y)) = -1 := by
    rw [map_smul, smul_apply, smul_eq_mul, neg_mul,
      inv_mul_cancel₀ (apply_timelike_ne_zero hF T (hN x) hy)]
  have huniq {L L' : (y : S) → TangentSpace I (F y)} {s : Set S}
      (hL : g.val.IsNullNormalOn J F L s) (hL' : g.val.IsNullNormalOn J F L' s) {y : S}
      (hy : y ∈ s) (h : g (F y) (L y) (T (F y)) = -1) (h' : g (F y) (L' y) (T (F y)) = -1) :
      L y = L' y := by
    obtain ⟨c, -, -, hc⟩ := hL.exists_continuousOn_eq_smul hL' hF
    rw [hc y hy, map_smul, smul_apply, h, smul_eq_mul, mul_neg_one, neg_inj] at h'
    rw [hc y hy, h', one_smul]
  refine ⟨fun y ↦ R y y, ⟨⟨fun y _ ↦ ?_, fun y _ ↦ (hR y).ne_zero y (hyU y),
    fun y _ ↦ (hR y).apply_mfderiv y (hyU y)⟩, fun y ↦ hR1 y y (hyU y)⟩, fun L hL ↦ ?_⟩
  · refine (((hR y).continuousOn.continuousAt ((hU y).mem_nhds (hyU y))).congr
      ?_).continuousWithinAt
    filter_upwards [(hU y).mem_nhds (hyU y)] with z hz
    exact congrArg (TotalSpace.mk' E (F z)) <|
      huniq ((hR y).mono inter_subset_left) ((hR z).mono inter_subset_right)
        (s := U y ∩ U z) ⟨hz, hyU z⟩ (hR1 y z hz) (hR1 z z (hyU z))
  · funext y
    exact huniq (hL.1.mono (subset_univ (U y))) (hR y) (hyU y) (hL.2 y) (hR1 y y (hyU y))

namespace TimeOrientation

variable (τ : g.TimeOrientation)

/-- **Global future-directed null normals.** In a time-oriented Lorentzian manifold, every null
hypersurface has a global null normal that is future-directed at every point. -/
theorem exists_isNullNormalOn_isFutureCausal (hF : g.val.IsNullHypersurface J F) :
    ∃ L : (y : S) → TangentSpace I (F y),
      g.val.IsNullNormalOn J F L univ ∧ ∀ y, τ.IsFutureCausal (L y) := by
  induction τ using TimeOrientation.ind with | h T => ?_
  obtain ⟨L, ⟨hL, hLT⟩, -⟩ := existsUnique_isNullNormalOn_apply_eq_neg_one hF T
  refine ⟨L, hL, fun y ↦ isFutureCausal_mk_iff.mpr ⟨?_, ?_⟩⟩
  · simpa using (hL.isNull hF (mem_univ y)).isCausal
  · rw [hLT]
    exact neg_one_lt_zero

variable {τ}

/-- **Uniqueness of future-directed null normals.** Two null normals of a null hypersurface on a
set that are future-directed there differ by a positive continuous factor. -/
theorem exists_continuousOn_pos_eq_smul (hF : g.val.IsNullHypersurface J F)
    {L L' : (y : S) → TangentSpace I (F y)} {s : Set S} (hL : g.val.IsNullNormalOn J F L s)
    (hL' : g.val.IsNullNormalOn J F L' s) (hfL : ∀ y ∈ s, τ.IsFutureCausal (L y))
    (hfL' : ∀ y ∈ s, τ.IsFutureCausal (L' y)) :
    ∃ c : S → ℝ, ContinuousOn c s ∧ (∀ y ∈ s, 0 < c y) ∧ ∀ y ∈ s, L' y = c y • L y := by
  induction τ using TimeOrientation.ind with | h T => ?_
  obtain ⟨c, hcont, -, hc⟩ := hL.exists_continuousOn_eq_smul hL' hF
  refine ⟨c, hcont, fun y hy ↦ ?_, hc⟩
  have h := (isFutureCausal_mk_iff.mp (hfL y hy)).2
  have h' := (isFutureCausal_mk_iff.mp (hfL' y hy)).2
  rw [hc y hy, map_smul, smul_apply, smul_eq_mul] at h'
  by_contra hneg
  exact h'.not_ge (mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hneg) h.le)

end TimeOrientation

end LorentzianMetric

end TauCeti.Manifold
