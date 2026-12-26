/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Null.OpticalFunction
public import TauCeti.Geometry.Manifold.Lorentzian.Null.Screen
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Trace.Free
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.NondegenerateMetric
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Smul

/-!
# The null second fundamental form and the expansion of a null hypersurface

Let `g` be a nondegenerate metric of any signature on `M`, with Levi-Civita connection `∇`, and let
`F : S → M` be a null hypersurface with null normal `L`. The *null second fundamental form* of `F`
with respect to `L` is

`B(X, Y) = g(∇_X L, Y)`

for `X`, `Y` in the screen space `T_y S / ℝ L`
(`TauCeti.Manifold.ContMDiffNondegenerateMetric.ScreenSpace`). It is well defined because
`g(∇_X L, L) = ½ X g(L, L) = 0` and because `g(∇_X L, Y)` is symmetric in tangent vectors `X`, `Y`.
Its trace with respect to the nondegenerate screen form is the *expansion* `θ`, and its trace-free
part is the *shear*.

If `L` is replaced by `f L`, then `B`, `θ` and the shear are multiplied by `f`. Moreover, their
values at `y` depend only on the vector `L y`: if `L' y = c L y`, they are multiplied by `c`. The
same holds for the *null Weingarten map* `X ↦ ∇_X L`, the endomorphism that represents `B`.

The form `(v, w) ↦ g(∇_v L, dF w)` on `T_y S` makes sense for every field `L` along `F`
(`tangentNullSecondFundamentalForm`). The definition of `B` descends it to the screen space whenever
that is possible, and is zero otherwise. For a differentiable null normal of a null hypersurface
which is `C²` at `y`, it is possible
(`IsNormalOn.nullSecondFundamentalForm_mk_mk`). The metric is only assumed to be `C¹`.

## Main definitions

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `tangentNullSecondFundamentalForm`: the form `g(∇_v L, dF w)` on the tangent space of `S`.
* `nullSecondFundamentalForm`: the null second fundamental form on the screen space.
* `nullWeingartenMap`: the endomorphism of the screen space that represents it, `X ↦ ∇_X L`.
* `nullExpansion`, `nullShear`: its trace and its trace-free part.

## Main results

* `IsNormalOn.nullSecondFundamentalForm_mk_mk`: well-definedness.
* `IsNormalOn.isSymm_nullSecondFundamentalForm`: symmetry.
* `eq_nullWeingartenMap_iff`, `screenForm_nullWeingartenMap_comm`: the null Weingarten map is
  determined by `B`, and is self-adjoint when `B` is symmetric.
* `nullSecondFundamentalForm_smul`, `nullWeingartenMap_smul`, `nullExpansion_smul`,
  `nullShear_smul`: the effect of rescaling the null normal.
* `IsNormalOn.nullSecondFundamentalForm_eq_smul_of_apply_eq`,
  `IsNormalOn.nullWeingartenMap_eq_smul_of_apply_eq`, `IsNormalOn.nullExpansion_eq_mul_of_apply_eq`
  and `IsNormalOn.nullShear_eq_smul_of_apply_eq`: the values at `y` depend only on `L y`.
* `IsOpticalFunctionOn.nullSecondFundamentalForm_neg_gradient_mk_mk`: for the levels of an optical
  function `u` and `L = -grad u`, it is minus the Hessian of `u`.

## References

* G. J. Galloway, *Null geometry and the Einstein equations*, 2004, §3, pp. 5–6.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  (F : S → M) (L : (y : S) → TangentSpace I (F y)) (y : S)

/-! ### The form on the tangent space -/

variable (J) in
/-- The bilinear form `(v, w) ↦ g(∇_v L, dF w)` on the tangent space of `S` at `y`, for a tangent
field `L` along `F : S → M`. -/
def tangentNullSecondFundamentalForm : LinearMap.BilinForm ℝ (TangentSpace J y) :=
  (g (F y)).toBilinForm.comp (cov.alongMap J F L y).toLinearMap (mfderiv J I F y).toLinearMap

@[simp]
theorem tangentNullSecondFundamentalForm_apply (v w : TangentSpace J y) :
    g.tangentNullSecondFundamentalForm J cov F L y v w =
      g (F y) (cov.alongMap J F L y v) (mfderiv J I F y w) := (rfl)

variable {g cov F L y}

/-- Rescaling a field `L` along `F` which is orthogonal to the tangent image at `y` by a function
`f`, differentiable at `y`, multiplies the form `g(∇_v L, dF w)` at `y` by `f y`: the term
`df(v) g(L, dF w)` vanishes. -/
theorem tangentNullSecondFundamentalForm_smul {f : S → ℝ} (hf : MDifferentiableAt J 𝓘(ℝ) f y)
    (hL : MDifferentiableAt J I.tangent (fun z ↦ TotalSpace.mk' E (F z) (L z)) y)
    (horth : ∀ w : TangentSpace J y, g (F y) (L y) (mfderiv J I F y w) = 0) :
    g.tangentNullSecondFundamentalForm J cov F (fun z ↦ f z • L z) y =
      f y • g.tangentNullSecondFundamentalForm J cov F L y := by
  have hc := mdifferentiableAt_sectionCoord F L hL
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F y))
  ext v w
  simp [cov.alongMap_fun_smul F L f hf hc, horth w]

/-! ### The null second fundamental form -/

open scoped Classical in
variable (g cov F L y) (J) in
/-- The **null second fundamental form** of `F : S → M` with respect to `L`: the bilinear form
`B(X, Y) = g(∇_X L, Y)` on the screen space of `F` at `y`. It is the form induced by
`tangentNullSecondFundamentalForm` if the radical of the induced form lies in both kernels of that
form, and zero otherwise. For a null normal `L` of a null hypersurface it is given on
representatives by `IsNormalOn.nullSecondFundamentalForm_mk_mk`. -/
def nullSecondFundamentalForm : LinearMap.BilinForm ℝ (g.ScreenSpace J F y) :=
  if h : LinearMap.ker (g.inducedForm J F y) ≤
        LinearMap.ker (g.tangentNullSecondFundamentalForm J cov F L y) ∧
      LinearMap.ker (g.inducedForm J F y) ≤
        LinearMap.ker (LinearMap.flip (g.tangentNullSecondFundamentalForm J cov F L y)) then
    (g.tangentNullSecondFundamentalForm J cov F L y).liftQ₂ _ _ h.1 h.2
  else 0

/-- The null second fundamental form on representatives, when the form on the tangent space
descends. -/
theorem nullSecondFundamentalForm_mk_mk_of_le
    (h1 : LinearMap.ker (g.inducedForm J F y) ≤
      LinearMap.ker (g.tangentNullSecondFundamentalForm J cov F L y))
    (h2 : LinearMap.ker (g.inducedForm J F y) ≤
      LinearMap.ker (LinearMap.flip (g.tangentNullSecondFundamentalForm J cov F L y)))
    (v w : TangentSpace J y) :
    g.nullSecondFundamentalForm J cov F L y (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) =
      g (F y) (cov.alongMap J F L y v) (mfderiv J I F y w) := by
  rw [nullSecondFundamentalForm, dite_eq_left ⟨h1, h2⟩, LinearMap.liftQ₂_mk,
    tangentNullSecondFundamentalForm_apply]

/-- The null second fundamental form is zero when the form on the tangent space does not descend. -/
theorem nullSecondFundamentalForm_of_not_le
    (h : ¬ (LinearMap.ker (g.inducedForm J F y) ≤
        LinearMap.ker (g.tangentNullSecondFundamentalForm J cov F L y) ∧
      LinearMap.ker (g.inducedForm J F y) ≤
        LinearMap.ker (LinearMap.flip (g.tangentNullSecondFundamentalForm J cov F L y)))) :
    g.nullSecondFundamentalForm J cov F L y = 0 := by
  rw [nullSecondFundamentalForm, dite_eq_right h]

/-- If two fields along `F` have proportional forms on the tangent space, then their null second
fundamental forms are proportional with the same factor. -/
private theorem nullSecondFundamentalForm_eq_smul_of_tangent {L' : (y : S) → TangentSpace I (F y)}
    {c : ℝ} (h : g.tangentNullSecondFundamentalForm J cov F L' y =
      c • g.tangentNullSecondFundamentalForm J cov F L y) :
    g.nullSecondFundamentalForm J cov F L' y = c • g.nullSecondFundamentalForm J cov F L y := by
  have hflip : (LinearMap.flip (g.tangentNullSecondFundamentalForm J cov F L' y)) =
      c • (LinearMap.flip (g.tangentNullSecondFundamentalForm J cov F L y)) := by
    rw [h]
    exact LinearMap.ext₂ fun v w ↦ by simp only [LinearMap.flip_apply, LinearMap.smul_apply]
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : g.tangentNullSecondFundamentalForm J cov F L' y = 0 := by rw [h, zero_smul]
    have h1 : (LinearMap.flip (g.tangentNullSecondFundamentalForm J cov F L' y)) = 0 := by
      rw [hflip, zero_smul]
    rw [zero_smul]
    refine LinearMap.ext₂ fun v w ↦ ?_
    induction v using Submodule.Quotient.induction_on with | H v => ?_
    induction w using Submodule.Quotient.induction_on with | H w => ?_
    rw [nullSecondFundamentalForm_mk_mk_of_le (by simp [h0]) (by simp [h1]),
      ← tangentNullSecondFundamentalForm_apply, h0]
    simp only [LinearMap.zero_apply]
  · by_cases hd : LinearMap.ker (g.inducedForm J F y) ≤
        LinearMap.ker (g.tangentNullSecondFundamentalForm J cov F L y) ∧
      LinearMap.ker (g.inducedForm J F y) ≤
        LinearMap.ker (LinearMap.flip (g.tangentNullSecondFundamentalForm J cov F L y))
    · refine LinearMap.ext₂ fun v w ↦ ?_
      induction v using Submodule.Quotient.induction_on with | H v => ?_
      induction w using Submodule.Quotient.induction_on with | H w => ?_
      rw [nullSecondFundamentalForm_mk_mk_of_le (by rw [h, LinearMap.ker_smul _ _ hc]; exact hd.1)
          (by rw [hflip, LinearMap.ker_smul _ _ hc]; exact hd.2),
        ← tangentNullSecondFundamentalForm_apply, h, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, LinearMap.smul_apply,
        nullSecondFundamentalForm_mk_mk_of_le hd.1 hd.2, tangentNullSecondFundamentalForm_apply]
    · rw [nullSecondFundamentalForm_of_not_le hd, smul_zero, nullSecondFundamentalForm_of_not_le
        (by rwa [hflip, h, LinearMap.ker_smul _ _ hc, LinearMap.ker_smul _ _ hc])]

/-- **Rescaling the null normal**: `B_{fL} = f B_L`. -/
theorem nullSecondFundamentalForm_smul {f : S → ℝ} (hf : MDifferentiableAt J 𝓘(ℝ) f y)
    (hL : MDifferentiableAt J I.tangent (fun z ↦ TotalSpace.mk' E (F z) (L z)) y)
    (horth : ∀ w : TangentSpace J y, g (F y) (L y) (mfderiv J I F y w) = 0) :
    g.nullSecondFundamentalForm J cov F (fun z ↦ f z • L z) y =
      f y • g.nullSecondFundamentalForm J cov F L y :=
  nullSecondFundamentalForm_eq_smul_of_tangent (tangentNullSecondFundamentalForm_smul hf hL horth)

/-- The null second fundamental form at `y` depends only on the germ of `L` at `y`. -/
theorem nullSecondFundamentalForm_congr {L' : (y : S) → TangentSpace I (F y)}
    (h : ∀ᶠ z in 𝓝 y, L' z = L z) :
    g.nullSecondFundamentalForm J cov F L' y = g.nullSecondFundamentalForm J cov F L y := by
  rw [← one_smul ℝ (g.nullSecondFundamentalForm J cov F L y)]
  refine nullSecondFundamentalForm_eq_smul_of_tangent ?_
  rw [one_smul]
  ext v w
  rw [tangentNullSecondFundamentalForm_apply, tangentNullSecondFundamentalForm_apply,
    cov.alongMap_congr F L' h]

namespace IsNormalOn

section MetricCompatible

variable {U : Set S} (hL : g.IsNormalOn J F L U) (hF : g.IsNullHypersurface J F)
  (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0) (hU : U ∈ 𝓝 y)
  (hLd : MDifferentiableAt J I.tangent (fun z ↦ TotalSpace.mk' E (F z) (L z)) y)
include hL hF hcov hk hU hLd

/-- The null line lies in the kernel of the form `g(∇_v L, dF w)` in the second variable: by metric
compatibility `g(∇_v L, L) = ½ v g(L, L) = 0`. -/
theorem ker_inducedForm_le_ker_flip :
    LinearMap.ker (g.inducedForm J F y) ≤
      LinearMap.ker (LinearMap.flip (g.tangentNullSecondFundamentalForm J cov F L y)) := by
  have hy : y ∈ U := mem_of_mem_nhds hU
  obtain ⟨x, hx⟩ := hL.mem_range_mfderiv hF hy
  rw [hL.ker_inducedForm_eq_span hF hy hx, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
  have hx' : mfderiv J I F y x = L y := hx
  ext v
  rw [LinearMap.flip_apply, tangentNullSecondFundamentalForm_apply, hx', LinearMap.zero_apply]
  refine hcov.apply_alongMap_self_eq_zero hk
    (hF.isImmersion.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero)
    (mdifferentiableAt_sectionCoord F L hLd
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F y))) (c := 0)
    (Filter.eventually_of_mem hU fun z hz ↦ ?_) v
  simpa using (LinearMap.BilinForm.isNull_iff.mp (hL.isNull hF hz)).1

/-- The covariant derivative of a null normal along a null hypersurface is tangent to it. -/
theorem alongMap_mem_range_mfderiv (v : TangentSpace J y) :
    cov.alongMap J F L y v ∈ (mfderiv J I F y).range := by
  have hy : y ∈ U := mem_of_mem_nhds hU
  obtain ⟨x, hx⟩ := hL.mem_range_mfderiv hF hy
  have hinj := hF.isImmersion.mfderiv_injective one_ne_zero y
  -- The tangent image is the orthogonal complement of its orthogonal complement `ℝ L`.
  rw [← LinearMap.BilinForm.orthogonal_orthogonal (g.nondegenerate (F y)) (g.symm (F y)).isRefl
    (mfderiv J I F y).range, hL.orthogonal_eq_span hinj hF.finrank_add_one hy,
    LinearMap.BilinForm.mem_orthogonal_iff]
  intro n hn
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hn
  have h : (LinearMap.flip (g.tangentNullSecondFundamentalForm J cov F L y)) x = 0 := by
    refine LinearMap.mem_ker.mp (hL.ker_inducedForm_le_ker_flip hF hcov hk hU hLd ?_)
    rw [hL.ker_inducedForm_eq_span hF hy hx]
    exact Submodule.mem_span_singleton_self x
  have h' : g (F y) (cov.alongMap J F L y v) (mfderiv J I F y x) = 0 := by
    simpa using LinearMap.congr_fun h v
  rw [ContinuousLinearMap.toBilinForm_apply, map_smul, smul_apply, g.apply_comm, ← hx]
  -- `mfderiv J I F y` and its underlying linear map agree on `x` by definition.
  exact (congrArg (c • ·) h').trans (smul_zero c)

end MetricCompatible

section LeviCivita

variable [IsManifold J 2 S] {U : Set S} (hL : g.IsNormalOn J F L U)
  (hF : g.IsNullHypersurface J F) (hcov : g.IsLeviCivitaConnection cov) (hk : k ≠ 0)
  (hU : U ∈ 𝓝 y) (hF2 : ContMDiffAt J I 2 F y)
  (hLd : MDifferentiableAt J I.tangent (fun z ↦ TotalSpace.mk' E (F z) (L z)) y)
include hL hF hcov hk hU hF2 hLd

/-- The form `g(∇_v L, dF w)` on the tangent space is symmetric for a null normal `L`. -/
theorem isSymm_tangentNullSecondFundamentalForm :
    (g.tangentNullSecondFundamentalForm J cov F L y).IsSymm := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have := hF.isImmersion.completeSpace y
  refine ⟨fun v w ↦ ?_⟩
  simpa using hcov.apply_alongMap_mfderiv_comm hk hF2
    (mdifferentiableAt_sectionCoord F L hLd
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F y)))
    (Filter.eventually_of_mem hU hL.apply_mfderiv) v w

/-- The null line lies in the kernel of the form `g(∇_v L, dF w)` in the first variable. -/
theorem ker_inducedForm_le_ker :
    LinearMap.ker (g.inducedForm J F y) ≤
      LinearMap.ker (g.tangentNullSecondFundamentalForm J cov F L y) := by
  rw [← (hL.isSymm_tangentNullSecondFundamentalForm hF hcov hk hU hF2 hLd).isRefl.ker_flip]
  exact hL.ker_inducedForm_le_ker_flip hF hcov.isMetricCompatible hk hU hLd

/-- **The null second fundamental form is well defined.** For a null normal `L`, differentiable at
`y`, of a null hypersurface `F` which is `C²` at `y`, it is `B([v], [w]) = g(∇_v L, dF w)`. -/
theorem nullSecondFundamentalForm_mk_mk (v w : TangentSpace J y) :
    g.nullSecondFundamentalForm J cov F L y (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) =
      g (F y) (cov.alongMap J F L y v) (mfderiv J I F y w) :=
  nullSecondFundamentalForm_mk_mk_of_le (hL.ker_inducedForm_le_ker hF hcov hk hU hF2 hLd)
    (hL.ker_inducedForm_le_ker_flip hF hcov.isMetricCompatible hk hU hLd) v w

/-- **The null second fundamental form is symmetric.** -/
theorem isSymm_nullSecondFundamentalForm :
    (g.nullSecondFundamentalForm J cov F L y).IsSymm := by
  refine ⟨fun v w ↦ ?_⟩
  induction v using Submodule.Quotient.induction_on with | H v => ?_
  induction w using Submodule.Quotient.induction_on with | H w => ?_
  have h := (hL.isSymm_tangentNullSecondFundamentalForm hF hcov hk hU hF2 hLd).eq v w
  rw [hL.nullSecondFundamentalForm_mk_mk hF hcov hk hU hF2 hLd,
    hL.nullSecondFundamentalForm_mk_mk hF hcov hk hU hF2 hLd]
  simpa using h

end LeviCivita

end IsNormalOn

/-- **The null second fundamental form at a point depends only on the null normal at that point.**
If two null normals, differentiable at `y`, of a null hypersurface satisfy `L' y = c L y`, then
`B_{L'} = c B_L` at `y`. -/
theorem IsNormalOn.nullSecondFundamentalForm_eq_smul_of_apply_eq
    {L' : (y : S) → TangentSpace I (F y)} {U : Set S} (hL : g.IsNormalOn J F L U)
    (hL' : g.IsNormalOn J F L' U) (hF : g.IsNullHypersurface J F) (hU : U ∈ 𝓝 y)
    (hLd : MDifferentiableAt J I.tangent (fun z ↦ TotalSpace.mk' E (F z) (L z)) y)
    (hLd' : MDifferentiableAt J I.tangent (fun z ↦ TotalSpace.mk' E (F z) (L' z)) y)
    {c : ℝ} (hc : L' y = c • L y) :
    g.nullSecondFundamentalForm J cov F L' y = c • g.nullSecondFundamentalForm J cov F L y := by
  have hy : y ∈ U := mem_of_mem_nhds hU
  have hmem := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F y)
  obtain ⟨f, -, -, hf⟩ := hL.exists_continuousOn_eq_smul hL' hF.isImmersion hF.finrank_add_one
  have hfc : f y = c := smul_left_injective ℝ (hL.ne_zero y hy) ((hf y hy).symm.trans hc)
  have hfd : MDifferentiableAt J 𝓘(ℝ) f y :=
    mdifferentiableAt_of_eventually_eq_smul_sectionAlong
      (mdifferentiableAt_sectionCoord F L hLd hmem)
      (mdifferentiableAt_sectionCoord F L' hLd' hmem) (Filter.eventually_of_mem hU hf)
      (hL.ne_zero y hy)
  rw [nullSecondFundamentalForm_congr (L := fun z ↦ f z • L z) (Filter.eventually_of_mem hU hf),
    nullSecondFundamentalForm_smul hfd hLd (hL.apply_mfderiv y hy), hfc]

/-! ### The Weingarten map -/

section FiniteDimensional

variable [FiniteDimensional ℝ E']

variable (g cov F L y) (J) in
/-- The **null Weingarten map** of `F` with respect to `L`: the endomorphism `b` of the screen space
with `h(b X, Y) = B(X, Y)`, for the screen form `h` and the null second fundamental form `B`. For a
null normal `L` of a null hypersurface it is `X ↦ ∇_X L`, see
`IsNormalOn.nullWeingartenMap_mk`. -/
def nullWeingartenMap : g.ScreenSpace J F y →ₗ[ℝ] g.ScreenSpace J F y :=
  (g.nullSecondFundamentalForm J cov F L y).symmCompOfNondegenerate (g.screenForm J F y)
    (g.nondegenerate_screenForm F y)

@[simp]
theorem screenForm_nullWeingartenMap (v w : g.ScreenSpace J F y) :
    g.screenForm J F y (g.nullWeingartenMap J cov F L y v) w =
      g.nullSecondFundamentalForm J cov F L y v w := by
  rw [nullWeingartenMap, LinearMap.BilinForm.symmCompOfNondegenerate_left_apply]

/-- The null Weingarten map is the only endomorphism `b` of the screen space with
`h(b X, Y) = B(X, Y)`. -/
theorem eq_nullWeingartenMap_iff {b : g.ScreenSpace J F y →ₗ[ℝ] g.ScreenSpace J F y} :
    b = g.nullWeingartenMap J cov F L y ↔
      ∀ v w, g.screenForm J F y (b v) w = g.nullSecondFundamentalForm J cov F L y v w := by
  refine ⟨?_, fun h ↦ LinearMap.ext fun v ↦
    sub_eq_zero.mp ((g.nondegenerate_screenForm F y).1 _ fun w ↦ ?_)⟩
  · rintro rfl v w
    exact screenForm_nullWeingartenMap v w
  · rw [map_sub, LinearMap.sub_apply, h, screenForm_nullWeingartenMap, sub_self]

/-- The null Weingarten map is self-adjoint for the screen form where the null second fundamental
form is symmetric, for instance for a null normal, see
`IsNormalOn.isSymm_nullSecondFundamentalForm`. -/
theorem screenForm_nullWeingartenMap_comm (h : (g.nullSecondFundamentalForm J cov F L y).IsSymm)
    (v w : g.ScreenSpace J F y) :
    g.screenForm J F y (g.nullWeingartenMap J cov F L y v) w =
      g.screenForm J F y v (g.nullWeingartenMap J cov F L y w) := by
  have h1 : g.nullSecondFundamentalForm J cov F L y v w =
      g.nullSecondFundamentalForm J cov F L y w v := h.eq v w
  have h2 : g.screenForm J F y v (g.nullWeingartenMap J cov F L y w) =
      g.screenForm J F y (g.nullWeingartenMap J cov F L y w) v := (g.isSymm_screenForm F y).eq _ _
  rw [h2, screenForm_nullWeingartenMap, screenForm_nullWeingartenMap, h1]

/-- If two null second fundamental forms are proportional, then the null Weingarten maps are
proportional with the same factor. -/
private theorem nullWeingartenMap_eq_smul_of_eq_smul {L' : (y : S) → TangentSpace I (F y)} {c : ℝ}
    (h : g.nullSecondFundamentalForm J cov F L' y = c • g.nullSecondFundamentalForm J cov F L y) :
    g.nullWeingartenMap J cov F L' y = c • g.nullWeingartenMap J cov F L y :=
  (eq_nullWeingartenMap_iff.mpr fun v w ↦ by
    rw [h, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, screenForm_nullWeingartenMap,
      LinearMap.smul_apply, LinearMap.smul_apply]).symm

/-- **Rescaling the null normal**: the null Weingarten map of `f L` is `f` times that of `L`. -/
theorem nullWeingartenMap_smul {f : S → ℝ} (hf : MDifferentiableAt J 𝓘(ℝ) f y)
    (hL : MDifferentiableAt J I.tangent (fun z ↦ TotalSpace.mk' E (F z) (L z)) y)
    (horth : ∀ w : TangentSpace J y, g (F y) (L y) (mfderiv J I F y w) = 0) :
    g.nullWeingartenMap J cov F (fun z ↦ f z • L z) y = f y • g.nullWeingartenMap J cov F L y :=
  nullWeingartenMap_eq_smul_of_eq_smul (nullSecondFundamentalForm_smul hf hL horth)

/-- **The null Weingarten map at a point depends only on the null normal at that point**: if
`L' y = c L y`, then `b_{L'} = c b_L` at `y`. -/
theorem IsNormalOn.nullWeingartenMap_eq_smul_of_apply_eq
    {L' : (y : S) → TangentSpace I (F y)} {U : Set S} (hL : g.IsNormalOn J F L U)
    (hL' : g.IsNormalOn J F L' U) (hF : g.IsNullHypersurface J F) (hU : U ∈ 𝓝 y)
    (hLd : MDifferentiableAt J I.tangent (fun z ↦ TotalSpace.mk' E (F z) (L z)) y)
    (hLd' : MDifferentiableAt J I.tangent (fun z ↦ TotalSpace.mk' E (F z) (L' z)) y)
    {c : ℝ} (hc : L' y = c • L y) :
    g.nullWeingartenMap J cov F L' y = c • g.nullWeingartenMap J cov F L y :=
  nullWeingartenMap_eq_smul_of_eq_smul
    (hL.nullSecondFundamentalForm_eq_smul_of_apply_eq hL' hF hU hLd hLd' hc)

/-- **The null Weingarten map is `X ↦ ∇_X L`.** If `dF w = ∇_v L`, then `b [v] = [w]`. Such a `w`
exists by `IsNormalOn.alongMap_mem_range_mfderiv`. -/
theorem IsNormalOn.nullWeingartenMap_mk [IsManifold J 2 S] {U : Set S}
    (hL : g.IsNormalOn J F L U) (hF : g.IsNullHypersurface J F)
    (hcov : g.IsLeviCivitaConnection cov) (hk : k ≠ 0) (hU : U ∈ 𝓝 y)
    (hF2 : ContMDiffAt J I 2 F y)
    (hLd : MDifferentiableAt J I.tangent (fun z ↦ TotalSpace.mk' E (F z) (L z)) y)
    {v w : TangentSpace J y} (hw : mfderiv J I F y w = cov.alongMap J F L y v) :
    g.nullWeingartenMap J cov F L y (Submodule.Quotient.mk v) = Submodule.Quotient.mk w := by
  refine sub_eq_zero.mp ((g.nondegenerate_screenForm F y).1 _ fun u ↦ ?_)
  induction u using Submodule.Quotient.induction_on with | H u => ?_
  rw [map_sub, LinearMap.sub_apply, screenForm_nullWeingartenMap,
    hL.nullSecondFundamentalForm_mk_mk hF hcov hk hU hF2 hLd, screenForm_mk_mk, hw, sub_self]

/-! ### The expansion and the shear -/

variable (g cov F L y) (J) in
/-- The **null expansion** `θ = tr B` of `F` with respect to `L`: the trace of the null second
fundamental form with respect to the screen form. -/
def nullExpansion : ℝ :=
  (g.screenForm J F y).traceOf (g.nondegenerate_screenForm F y)
    (g.nullSecondFundamentalForm J cov F L y)

theorem nullExpansion_def :
    g.nullExpansion J cov F L y = (g.screenForm J F y).traceOf (g.nondegenerate_screenForm F y)
      (g.nullSecondFundamentalForm J cov F L y) := (rfl)

/-- The null expansion is the trace of the null Weingarten map. -/
theorem nullExpansion_eq_trace :
    g.nullExpansion J cov F L y =
      LinearMap.trace ℝ (g.ScreenSpace J F y) (g.nullWeingartenMap J cov F L y) :=
  (g.screenForm J F y).traceOf_eq_trace _ screenForm_nullWeingartenMap

/-- In an orthogonal basis `e` of the screen space, `θ = ∑ i, B(e_i, e_i) / h(e_i, e_i)`. -/
theorem nullExpansion_eq_sum_div {ι : Type*} [Fintype ι] (b : Basis ι ℝ (g.ScreenSpace J F y))
    (hb : (g.screenForm J F y).IsOrthoᵢ b) :
    g.nullExpansion J cov F L y =
      ∑ i, g.nullSecondFundamentalForm J cov F L y (b i) (b i) /
        g.screenForm J F y (b i) (b i) := by
  rw [nullExpansion_def, (g.screenForm J F y).traceOf_eq_sum_inv_smul _ _ b hb]
  simp [inv_mul_eq_div]

variable (g cov F L y) (J) in
/-- The **null shear** of `F` with respect to `L`: the trace-free part `B - (θ / m) h` of the null
second fundamental form `B`, for the screen form `h` on the `m`-dimensional screen space. -/
def nullShear : LinearMap.BilinForm ℝ (g.ScreenSpace J F y) :=
  (g.screenForm J F y).traceFreePartOf (g.nondegenerate_screenForm F y)
    (g.nullSecondFundamentalForm J cov F L y)

theorem nullShear_def :
    g.nullShear J cov F L y = (g.screenForm J F y).traceFreePartOf (g.nondegenerate_screenForm F y)
      (g.nullSecondFundamentalForm J cov F L y) := (rfl)

@[simp]
theorem nullShear_apply (v w : g.ScreenSpace J F y) :
    g.nullShear J cov F L y v w = g.nullSecondFundamentalForm J cov F L y v w -
      g.nullExpansion J cov F L y / finrank ℝ (g.ScreenSpace J F y) * g.screenForm J F y v w := by
  rw [nullShear_def, LinearMap.BilinForm.traceFreePartOf_apply_apply, nullExpansion_def]

/-- The null shear is trace free. -/
@[simp]
theorem traceOf_nullShear :
    (g.screenForm J F y).traceOf (g.nondegenerate_screenForm F y) (g.nullShear J cov F L y) = 0 :=
  LinearMap.BilinForm.traceOf_traceFreePartOf _ _ _

/-- The null shear vanishes exactly when the null second fundamental form is a multiple of the
screen form. -/
theorem nullShear_eq_zero_iff :
    g.nullShear J cov F L y = 0 ↔
      ∃ c : ℝ, g.nullSecondFundamentalForm J cov F L y = c • g.screenForm J F y :=
  LinearMap.BilinForm.traceFreePartOf_eq_zero_iff _ _

/-- The null shear is symmetric where the null second fundamental form is, for instance for a null
normal, see `IsNormalOn.isSymm_nullSecondFundamentalForm`. -/
theorem isSymm_nullShear (h : (g.nullSecondFundamentalForm J cov F L y).IsSymm) :
    (g.nullShear J cov F L y).IsSymm :=
  h.traceFreePartOf _ _ (g.isSymm_screenForm F y)

/-- If `B = c h`, then `θ = c m` for the dimension `m` of the screen space. -/
theorem nullExpansion_eq_of_eq_smul {c : ℝ}
    (h : g.nullSecondFundamentalForm J cov F L y = c • g.screenForm J F y) :
    g.nullExpansion J cov F L y = c * finrank ℝ (g.ScreenSpace J F y) := by
  rw [nullExpansion_def, h, map_smul, LinearMap.BilinForm.traceOf_self, smul_eq_mul]

/-- **Rescaling the null normal**: `θ_{fL} = f θ_L`. -/
theorem nullExpansion_smul {f : S → ℝ} (hf : MDifferentiableAt J 𝓘(ℝ) f y)
    (hL : MDifferentiableAt J I.tangent (fun z ↦ TotalSpace.mk' E (F z) (L z)) y)
    (horth : ∀ w : TangentSpace J y, g (F y) (L y) (mfderiv J I F y w) = 0) :
    g.nullExpansion J cov F (fun z ↦ f z • L z) y = f y * g.nullExpansion J cov F L y := by
  rw [nullExpansion_def, nullSecondFundamentalForm_smul hf hL horth, map_smul, smul_eq_mul,
    nullExpansion_def]

/-- **Rescaling the null normal**: the shear of `f L` is `f` times the shear of `L`. -/
theorem nullShear_smul {f : S → ℝ} (hf : MDifferentiableAt J 𝓘(ℝ) f y)
    (hL : MDifferentiableAt J I.tangent (fun z ↦ TotalSpace.mk' E (F z) (L z)) y)
    (horth : ∀ w : TangentSpace J y, g (F y) (L y) (mfderiv J I F y w) = 0) :
    g.nullShear J cov F (fun z ↦ f z • L z) y = f y • g.nullShear J cov F L y := by
  rw [nullShear_def, nullSecondFundamentalForm_smul hf hL horth, map_smul, nullShear_def]

/-- **The null expansion at a point depends only on the null normal at that point**: if
`L' y = c L y`, then `θ_{L'} = c θ_L` at `y`. In particular the sign of `θ` is unchanged by a
positive rescaling. -/
theorem IsNormalOn.nullExpansion_eq_mul_of_apply_eq
    {L' : (y : S) → TangentSpace I (F y)} {U : Set S} (hL : g.IsNormalOn J F L U)
    (hL' : g.IsNormalOn J F L' U) (hF : g.IsNullHypersurface J F) (hU : U ∈ 𝓝 y)
    (hLd : MDifferentiableAt J I.tangent (fun z ↦ TotalSpace.mk' E (F z) (L z)) y)
    (hLd' : MDifferentiableAt J I.tangent (fun z ↦ TotalSpace.mk' E (F z) (L' z)) y)
    {c : ℝ} (hc : L' y = c • L y) :
    g.nullExpansion J cov F L' y = c * g.nullExpansion J cov F L y := by
  rw [nullExpansion_def, hL.nullSecondFundamentalForm_eq_smul_of_apply_eq hL' hF hU hLd hLd' hc,
    map_smul, smul_eq_mul, nullExpansion_def]

/-- **The null shear at a point depends only on the null normal at that point**: if `L' y = c L y`,
then the shear of `L'` at `y` is `c` times the shear of `L`. -/
theorem IsNormalOn.nullShear_eq_smul_of_apply_eq
    {L' : (y : S) → TangentSpace I (F y)} {U : Set S} (hL : g.IsNormalOn J F L U)
    (hL' : g.IsNormalOn J F L' U) (hF : g.IsNullHypersurface J F) (hU : U ∈ 𝓝 y)
    (hLd : MDifferentiableAt J I.tangent (fun z ↦ TotalSpace.mk' E (F z) (L z)) y)
    (hLd' : MDifferentiableAt J I.tangent (fun z ↦ TotalSpace.mk' E (F z) (L' z)) y)
    {c : ℝ} (hc : L' y = c • L y) :
    g.nullShear J cov F L' y = c • g.nullShear J cov F L y := by
  rw [nullShear_def, hL.nullSecondFundamentalForm_eq_smul_of_apply_eq hL' hF hU hLd hLd' hc,
    map_smul, nullShear_def]

end FiniteDimensional

/-! ### Optical functions -/

/-- **The null second fundamental form of the levels of an optical function.** Let `u` be an optical
function, `C²` at `F y`, and let `F` be a null hypersurface, `C²` at `y`, along which `u` is
constant near `y`. With respect to the null normal `L = -grad u`, the null second fundamental form
is `B([v], [w]) = -g(∇_{dF v} grad u, dF w)`, minus the Hessian of `u`. -/
theorem IsOpticalFunctionOn.nullSecondFundamentalForm_neg_gradient_mk_mk [IsManifold J 2 S]
    {u : M → ℝ} {U : Set M} (hu : g.IsOpticalFunctionOn u U) (hcov : g.IsLeviCivitaConnection cov)
    (hk : 1 ≤ k) (hF : g.IsNullHypersurface J F) (hFU : F y ∈ U)
    (hconst : ∀ᶠ z in 𝓝 y, u (F z) = u (F y)) (hu2 : ContMDiffAt I 𝓘(ℝ) 2 u (F y))
    (hF2 : ContMDiffAt J I 2 F y) (v w : TangentSpace J y) :
    g.nullSecondFundamentalForm J cov F (fun z ↦ -g.gradient u (F z)) y
        (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) =
      -g (F y) (cov (g.gradient u) (F y) (mfderiv J I F y v)) (mfderiv J I F y w) := by
  have hFd : MDifferentiableAt J I F y := hF2.mdifferentiableAt two_ne_zero
  have hG := g.mdifferentiableAt_gradient hk hu2
  have hG' : MDiffAt (T% (fun x ↦ -g.gradient u x)) (F y) := by
    simpa only [gradient_neg] using g.mdifferentiableAt_gradient (u := -u) hk hu2.neg
  obtain ⟨V, hV, hL⟩ := hu.exists_isNormalOn_neg_gradient (J := J) hF.continuous hFU hconst
  rw [hL.nullSecondFundamentalForm_mk_mk hF hcov (zero_lt_one.trans_le hk).ne' hV hF2
      (hG'.comp y hFd),
    cov.alongMap_fun_neg, cov.alongMap_pullback F hFd hG]
  simp

end TauCeti.Manifold.ContMDiffNondegenerateMetric
