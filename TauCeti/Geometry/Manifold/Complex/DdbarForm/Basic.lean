/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.QuadraticLeviForm
public import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
public import TauCeti.Geometry.Manifold.Complex.LeviForm
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# The real (1,1)-form `i∂∂bar u` on a complex manifold

Let `M` be a complex manifold modelled on `𝓘(ℂ, E)`, and let `u : M → ℝ`. The Hermitian form of
the real (1,1)-form `i∂∂bar u` at `x` is `2·L_u(x)`, where `L_u(x)` is the Levi form
`TauCeti.manifoldLeviForm E u x`, and `i∂∂bar u` itself is the imaginary part of this Hermitian
form: `(i∂∂bar u)(v, w) = 2·Im L_u(x)(v, w)`. With this normalization
`i∂∂bar |z|² = i Σ dz_j ∧ dzbar_j` on `ℂⁿ`, twice the standard Kähler form.

This file defines `TauCeti.ddbarForm E u`, a rough real two-form on the underlying real manifold
(`TauCeti.RoughForm 𝓘(ℝ, E) M ℝ 2`), by `(v, w) ↦ Im L_u(x)(v, w) - Im L_u(x)(w, v)`. This
expression is alternating for every `u`, and it is `2·Im L_u(x)(v, w)` as soon as `u` is `C²` at
`x`, since `L_u(x)` is then Hermitian (`TauCeti.isSymm_manifoldLeviForm`).

## Main definitions

* `TauCeti.ddbarForm E u`: the real two-form `i∂∂bar u`.
* `TauCeti.negHalfCompI`: the map `A ↦ -(1/2) A(i ·)` on real covectors, which sends `du` to
  `(1/2) dᶜ u`.

## Main results

* `TauCeti.ddbarForm_apply_of_contMDiffAt`: `(i∂∂bar u)(v, w) = 2·Im L_u(v, w)` for `C²` `u`.
* `TauCeti.ddbarForm_apply_I_smul`: `i∂∂bar u` is invariant under the complex structure, that is,
  of type (1,1).
* `TauCeti.mk_ddbarForm_apply_eq_two_mul_manifoldLeviForm`: the Hermitian form
  `(i∂∂bar u)(v, J w) + i·(i∂∂bar u)(v, w)` of `i∂∂bar u` is `2·L_u`.
* `TauCeti.ddbarForm_apply_of_mem_maximalAtlas`: `i∂∂bar u` may be computed in any holomorphic
  chart.
* `TauCeti.ddbarForm_comp_apply`: `i∂∂bar (u ∘ g)` is the pullback of `i∂∂bar u` for holomorphic
  `g`.
* `TauCeti.isSmoothForm_ddbarForm`: for `C²` `u`, the form `i∂∂bar u` is continuous.
* `TauCeti.ddbarForm_const`, `TauCeti.ddbarForm_add`, `TauCeti.ddbarForm_neg`,
  `TauCeti.ddbarForm_smul`: `i∂∂bar c = 0` and `i∂∂bar` is real linear on `C²` functions.
* `TauCeti.ddbarForm_modelSpace_apply_of_contDiffAt`: on a complex vector space, for `C²` `u`,
  `(i∂∂bar u)(v, w) = (D²u(w, i v) - D²u(v, i w)) / 2`.
* `TauCeti.ddbarForm_eq_extDeriv`: on a complex vector space, for `C²` `u`,
  `i∂∂bar u = d(-(1/2) du(i ·))`.
* `TauCeti.contDiffAt_ddbarForm` and `TauCeti.extDeriv_ddbarForm_eq_zero`: on a complex vector
  space, `i∂∂bar u` is `C^m` at a point where `u` is `C^(m+2)`, and closed at a point where `u` is
  `C³`.
* `TauCeti.ddbarForm_norm_sq`: on a complex inner product space,
  `(i∂∂bar |z|²)(v, w) = 2·Im ⟪v, w⟫`.

## References

* G. Székelyhidi, *Fully non-linear elliptic equations on compact Hermitian manifolds*,
  J. Differential Geom. 109 (2018), Section 2.
* B. Guo, D. H. Phong and F. Tong, *On L∞ estimates for complex Monge–Ampère equations*,
  Ann. of Math. 198 (2023), Section 2.
-/

public section

open Complex Filter Function Set Topology
open scoped ComplexConjugate ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] {u w : M → ℝ} {x : M}

variable (E) in
/-- The real (1,1)-form `i∂∂bar u` of a real function `u` on a complex manifold, as a rough two-form
on the underlying real manifold: at `x`, `(v, w) ↦ Im L_u(x)(v, w) - Im L_u(x)(w, v)`, where
`L_u(x)` is the Levi form `TauCeti.manifoldLeviForm E u x`. It is alternating for every `u`, and
equals `2·Im L_u(x)(v, w)` when `u` is `C²` at `x` (`TauCeti.ddbarForm_apply_of_contMDiffAt`). -/
def ddbarForm (u : M → ℝ) : RoughForm 𝓘(ℝ, E) M ℝ 2 := fun x ↦
  ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ
    (imLeviFormCLM (u ∘ (chartAt E x).symm) (chartAt E x x))

/-- `i∂∂bar u` at `x` is the alternation of the imaginary part of the Levi form of the coordinate
expression of `u` in the preferred chart at `x`. -/
theorem ddbarForm_def (u : M → ℝ) (x : M) :
    ddbarForm E u x = ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ
      (imLeviFormCLM (u ∘ (chartAt E x).symm) (chartAt E x x)) :=
  (rfl)

/-- The value of `i∂∂bar u` on two tangent vectors, in terms of the Levi form. -/
theorem ddbarForm_apply (u : M → ℝ) (x : M) (v : Fin 2 → E) :
    ddbarForm E u x v =
      (manifoldLeviForm E u x (v 0) (v 1)).im - (manifoldLeviForm E u x (v 1) (v 0)).im :=
  (ContinuousAlternatingMap.alternatizeBilinCLM_apply _ v).trans (by
    rw [imLeviFormCLM_apply, imLeviFormCLM_apply, manifoldLeviForm_def])

/-- The value of `i∂∂bar u` on the pair `(v, w)`, in terms of the Levi form. -/
theorem ddbarForm_apply_vecCons (u : M → ℝ) (x : M) (v w : E) :
    ddbarForm E u x ![v, w] =
      (manifoldLeviForm E u x v w).im - (manifoldLeviForm E u x w v).im :=
  ddbarForm_apply u x _

/-- For `u` which is `C²` at `x`, `(i∂∂bar u)(v, w) = 2·Im L_u(x)(v, w)`. -/
theorem ddbarForm_apply_of_contMDiffAt (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u x) (v w : E) :
    ddbarForm E u x ![v, w] = 2 * (manifoldLeviForm E u x v w).im := by
  rw [ddbarForm_apply_vecCons, ← (isSymm_manifoldLeviForm hu).eq v w]
  simp only [conj_im]
  ring

/-- **`i∂∂bar u` has type (1,1).** It is invariant under the complex structure `J = I • ·`, because
the Levi form is sesquilinear. -/
@[simp]
theorem ddbarForm_apply_I_smul (u : M → ℝ) (x : M) (v w : E) :
    ddbarForm E u x ![I • v, I • w] = ddbarForm E u x ![v, w] := by
  rw [ddbarForm_apply_vecCons, ddbarForm_apply_vecCons, manifoldLeviForm_I_smul_I_smul,
    manifoldLeviForm_I_smul_I_smul]

/-- **The Hermitian form of `i∂∂bar u` is `2·L_u`.** For `u` which is `C²` at `x`, the Hermitian
form `H(v, w) = (i∂∂bar u)(v, J w) + i·(i∂∂bar u)(v, w)` of the real (1,1)-form `i∂∂bar u` at `x`
is twice the Levi form of `u` at `x`. -/
theorem mk_ddbarForm_apply_eq_two_mul_manifoldLeviForm (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u x)
    (v w : E) :
    (⟨ddbarForm E u x ![v, I • w], ddbarForm E u x ![v, w]⟩ : ℂ) =
      2 * manifoldLeviForm E u x v w := by
  rw [ddbarForm_apply_of_contMDiffAt hu, ddbarForm_apply_of_contMDiffAt hu]
  apply Complex.ext <;> simp

/-- `i∂∂bar u` at `x` depends only on the germ of `u` at `x`. -/
theorem ddbarForm_congr_of_eventuallyEq (h : u =ᶠ[𝓝 x] w) :
    ddbarForm E u x = ddbarForm E w x := by
  rw [ddbarForm_def, ddbarForm_def]
  congr 1
  ext a b
  rw [imLeviFormCLM_apply, imLeviFormCLM_apply, ← manifoldLeviForm_def, ← manifoldLeviForm_def,
    manifoldLeviForm_congr_of_eventuallyEq h]

/-- **`i∂∂bar c = 0`** for every constant `c`. -/
@[simp]
theorem ddbarForm_const (c : ℝ) : ddbarForm E (fun _ : M ↦ c) = 0 := by
  funext x
  simp only [ddbarForm_def, Function.comp_def, imLeviFormCLM_const]
  exact map_zero _

/-- **The sum rule** `i∂∂bar (u + w) = i∂∂bar u + i∂∂bar w` at a point where both functions are
`C²`. -/
theorem ddbarForm_add (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u x)
    (hw : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 w x) :
    ddbarForm E (u + w) x = ddbarForm E u x + ddbarForm E w x := by
  rw [ddbarForm_def, ddbarForm_def, ddbarForm_def, Pi.add_comp,
    imLeviFormCLM_add hu.contDiffAt_comp_chartAt_symm hw.contDiffAt_comp_chartAt_symm]
  exact map_add _ _ _

/-- `i∂∂bar (-u) = -i∂∂bar u`. -/
@[simp]
theorem ddbarForm_neg (u : M → ℝ) : ddbarForm E (-u) = -ddbarForm E u := by
  funext x
  rw [Pi.neg_apply, ddbarForm_def, ddbarForm_def, Pi.neg_comp, imLeviFormCLM_neg]
  exact map_neg _ _

/-- `i∂∂bar (a • u) = a • i∂∂bar u` for a real constant `a`. -/
@[simp]
theorem ddbarForm_smul (a : ℝ) (u : M → ℝ) : ddbarForm E (a • u) = a • ddbarForm E u := by
  funext x
  rw [Pi.smul_apply, ddbarForm_def, ddbarForm_def, Pi.smul_comp, imLeviFormCLM_smul]
  exact map_smul _ _ _

/-! ### Pullback by holomorphic maps -/

/-- **`i∂∂bar (u ∘ g) = g^* i∂∂bar u`** for `g` complex `C²` at `x` and `u` real `C²` at `g x`. -/
theorem ddbarForm_comp_apply {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] {g : M → N} {u : N → ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) 2 u (g x)) (hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) 2 g x)
    (v w : E) :
    ddbarForm E (u ∘ g) x ![v, w] =
      ddbarForm F u (g x) ![mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) g x v, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) g x w] := by
  -- The vectors on the right are tangent vectors at `g x`, elements of the model space `F`.
  rw [ddbarForm_apply_vecCons, manifoldLeviForm_comp_apply hu hg, manifoldLeviForm_comp_apply hu hg]
  exact (ddbarForm_apply_vecCons u (g x) _ _).symm

/-! ### Charts and continuity -/

section Chart

variable {e : OpenPartialHomeomorph M E}

/-- **`i∂∂bar u` in a holomorphic chart.** Let `e` be a chart of the holomorphic `C²` maximal atlas
with `x` in its source, and let `u` be `C²` at `x`. Then `(i∂∂bar u)(x)(v, w)` is computed from the
Levi form of the coordinate expression `u ∘ e.symm` at `e x`, evaluated on the images of `v` and
`w` under the derivative of `e`. -/
theorem ddbarForm_apply_of_mem_maximalAtlas (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 2 M)
    (hx : x ∈ e.source) (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u x) (v w : E) :
    ddbarForm E u x ![v, w] =
      (leviForm (u ∘ e.symm) (e x) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e x v)
          (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e x w)).im -
        (leviForm (u ∘ e.symm) (e x) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e x w)
          (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e x v)).im := by
  rw [ddbarForm_apply_vecCons, leviForm_comp_symm_apply_of_mem_maximalAtlas he hx hu,
    leviForm_comp_symm_apply_of_mem_maximalAtlas he hx hu]

/-- In the preferred chart at `x₀`, the coordinate expression of `i∂∂bar u` is, on the chart target,
the alternation of the imaginary part of the Levi form of `u ∘ (chartAt E x₀).symm`. -/
theorem inChartAt_ddbarForm [IsManifold 𝓘(ℂ, E) 2 M] (x₀ : M) {z : E}
    (hz : z ∈ (chartAt E x₀).target)
    (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u ((chartAt E x₀).symm z)) :
    (ddbarForm E u).inChartAt x₀ z =
      ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ
        (imLeviFormCLM (u ∘ (chartAt E x₀).symm) z) := by
  set c := chartAt E x₀
  set y := (extChartAt 𝓘(ℝ, E) x₀).symm z
  have hyc : y = c.symm z := by simp [y, c]
  have hy : y ∈ c.source := hyc ▸ c.map_target hz
  have hcy : c y = z := hyc ▸ c.right_inv hz
  have hzt : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := by simpa using hz
  have hmd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) c y :=
    mdifferentiableAt_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2) (IsManifold.chart_mem_maximalAtlas x₀)) hy
  -- The complex derivative of the chart at `y`, which is its real derivative, inverts the real
  -- derivative of its inverse.
  have hinv (v : E) : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) c y
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z v) = v := by
    have h := congr($(mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
      (I := 𝓘(ℝ, E)) hzt) v)
    simp only [extChartAt_coe, modelWithCornersSelf_coe, id_comp, comp_apply] at h
    exact (hmd.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ _).symm.trans h
  have key (a b : E) : manifoldLeviForm E u y
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z a)
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z b) =
        leviForm (u ∘ c.symm) z a b :=
    (leviForm_comp_symm_apply_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀) hy
      (hyc ▸ hu) _ _).symm.trans (by rw [hinv, hinv, hcy])
  refine _root_.ContinuousAlternatingMap.ext fun v ↦
    (RoughForm.inChartAt_apply _ _ _ _).trans <| (ddbarForm_apply u y _).trans ?_
  rw [ContinuousAlternatingMap.alternatizeBilinCLM_apply, imLeviFormCLM_apply, imLeviFormCLM_apply,
    key, key]

/-- **`i∂∂bar u` is continuous for `C²` `u`.** For a `C²` function `u` on a complex manifold, the
real (1,1)-form `i∂∂bar u` is a continuous section: in a holomorphic chart its coefficients are the
continuous second derivatives of the coordinate expression of `u`. -/
theorem isSmoothForm_ddbarForm [IsManifold 𝓘(ℂ, E) 2 M] (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) :
    IsSmoothForm 𝓘(ℝ, E) 0 (ddbarForm E u) := by
  refine IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun x₀ ↦ ?_
  set c := chartAt E x₀
  have hC2 : ContDiffOn ℝ 2 (u ∘ c.symm) c.target :=
    contMDiffOn_iff_contDiffOn.1 (hu.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, E))))
  have hcont : ContinuousOn (fun z ↦ ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ
      (imLeviFormCLM (u ∘ c.symm) z)) c.target :=
    (ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ).continuous.comp_continuousOn
      (continuousOn_imLeviFormCLM c.open_target hC2)
  simp only [extChartAt_coe, modelWithCornersSelf_coe, id_comp, range_id, contDiffWithinAt_univ]
  exact contDiffAt_zero.2 ⟨c.target, c.open_target.mem_nhds (mem_chart_target E x₀),
    hcont.congr fun z hz ↦ inChartAt_ddbarForm x₀ hz (hu _)⟩

end Chart

/-! ### On a complex vector space -/

/-- On the model space, `i∂∂bar u` is the alternation of the imaginary part of the Levi form, as a
form at `z`. -/
theorem ddbarForm_modelSpace (u : E → ℝ) (z : E) :
    ddbarForm E u z =
      ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ (imLeviFormCLM u z) := by
  refine (ddbarForm_def u z).trans ?_
  -- The preferred chart of the model space is the identity.
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
    CompTriple.comp_eq, id_eq]
  -- The two sides are now the same form, stated once on the tangent space at `z` and once on `E`,
  -- which is that tangent space by definition.
  rfl

/-- The form `i∂∂bar u` at `x` is `i∂∂bar` of the coordinate expression of `u` in the preferred
chart at `x`. -/
theorem ddbarForm_comp_chartAt_symm (u : M → ℝ) (x : M) :
    ddbarForm E (u ∘ (chartAt E x).symm) (chartAt E x x) = ddbarForm E u x :=
  -- The two sides are forms on the tangent spaces of `E` at `chartAt E x x` and of `M` at `x`,
  -- which are both `E` by definition.
  (ddbarForm_modelSpace _ _).trans (ddbarForm_def u x).symm

/-- On the model space, `i∂∂bar u` is the alternation of the imaginary part of the Levi form. -/
theorem ddbarForm_modelSpace_apply (u : E → ℝ) (z v w : E) :
    ddbarForm E u z ![v, w] = (leviForm u z v w).im - (leviForm u z w v).im := by
  simp [ddbarForm_apply_vecCons]

/-- **`i∂∂bar u` through the second derivative.** On the model space, where `u` is `C²`,
`(i∂∂bar u)(v, w) = (D²u(w, i v) - D²u(v, i w)) / 2`. The right side is the exterior derivative of
the one-form `(1/2) dᶜ u = -(1/2) du(i ·)`. -/
theorem ddbarForm_modelSpace_apply_of_contDiffAt {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ 2 u z)
    (v w : E) :
    ddbarForm E u z ![v, w] =
      (2 : ℝ)⁻¹ * (fderiv ℝ (fderiv ℝ u) z w (I • v) - fderiv ℝ (fderiv ℝ u) z v (I • w)) := by
  have hsymm := hu.isSymmSndFDerivAt (by simp)
  rw [ddbarForm_modelSpace_apply, im_leviForm_apply, im_leviForm_apply, hsymm (I • v) w,
    hsymm (I • w) v]
  ring

/-- The real-linear map `A ↦ (v ↦ -(1/2) A (i • v))` on real covectors. It sends the differential
`du` of a real function to the covector of the one-form `(1/2) dᶜ u`. -/
def negHalfCompI : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
  (-2⁻¹ : ℝ) • (ContinuousLinearMap.compL ℝ E E ℝ).flip (I • ContinuousLinearMap.id ℝ E)

@[simp]
theorem negHalfCompI_apply_apply (A : E →L[ℝ] ℝ) (v : E) :
    negHalfCompI A v = -2⁻¹ * A (I • v) := by
  simp [negHalfCompI]

/-- **`i∂∂bar u = d ((1/2) dᶜ u)`** on a complex vector space, where `u` is `C²`. -/
theorem ddbarForm_eq_extDeriv {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ 2 u z) :
    (ddbarForm E u z : E [⋀^Fin 2]→L[ℝ] ℝ) = extDeriv (fun y ↦
      ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (negHalfCompI (fderiv ℝ u y))) z := by
  have hd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hL : HasFDerivAt (fun y ↦ negHalfCompI (fderiv ℝ u y))
      (negHalfCompI ∘L fderiv ℝ (fderiv ℝ u) z) z := negHalfCompI.hasFDerivAt.comp z hd
  have hD (a b : E) : fderiv ℝ (fun y ↦ negHalfCompI (fderiv ℝ u y)) z a b =
      -2⁻¹ * fderiv ℝ (fderiv ℝ u) z a (I • b) := by
    rw [hL.fderiv, ContinuousLinearMap.comp_apply, negHalfCompI_apply_apply]
  -- The form `ddbarForm E u z` is stated on the tangent space of `E` at `z`, which is `E` by
  -- definition. The statement reads it as a form on `E`, where `extDeriv` lives, so the two lemmas
  -- below are applied as terms: rewriting with them does not match.
  refine _root_.ContinuousAlternatingMap.ext fun (v : Fin 2 → E) ↦ ?_
  rw [← FinVec.etaExpand_eq v]
  refine (ddbarForm_modelSpace_apply_of_contDiffAt hu (v 0) (v 1)).trans
    (Eq.trans ?_ (extDeriv_ofSubsingletonLIE_apply_pair z (v 0) (v 1)).symm)
  rw [hD, hD]
  ring

/-- On a complex vector space, `i∂∂bar u` is `C^m` where `u` is `C^(m+2)`. -/
theorem contDiffAt_ddbarForm {m : ℕ∞ω} {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ (m + 2) u z) :
    ContDiffAt (E := E) (F := E [⋀^Fin 2]→L[ℝ] ℝ) ℝ m (ddbarForm E u) z := by
  have h₂ : ContDiffAt ℝ m (fderiv ℝ (fderiv ℝ u)) z :=
    (hu.fderiv_right (m := m + 1) (by rw [add_assoc, one_add_one_eq_two])).fderiv_right le_rfl
  have h : ContDiffAt ℝ m (imLeviFormCLM u) z := by
    have hL := ContinuousLinearMap.contDiff (n := m) (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ)
      (F := E →L[ℝ] E →L[ℝ] ℝ) (ContinuousLinearMap.imLeviFormL E)
    exact (hL.contDiffAt.comp z h₂).congr_of_eventuallyEq
      (.of_eq (funext fun y ↦ imLeviFormCLM_def u y))
  have hA := ContinuousLinearMap.contDiff (n := m) (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ)
    (F := E [⋀^Fin 2]→L[ℝ] ℝ) (ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ)
  -- The form `ddbarForm E u y` is stated on the tangent space of `E` at `y`, with values in the
  -- trivial bundle; these are `E` and `ℝ` by definition. This is why the target space `F` is given
  -- in the statement, and why `ddbarForm_modelSpace` is applied as a term.
  exact (hA.contDiffAt.comp z h).congr_of_eventuallyEq
    (.of_eq (funext fun y ↦ ddbarForm_modelSpace u y))

/-- On a complex vector space, `i∂∂bar u` is closed at every point where `u` is `C³`. -/
theorem extDeriv_ddbarForm_eq_zero {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ 3 u z) :
    extDeriv (E := E) (F := ℝ) (ddbarForm E u) z = 0 := by
  -- The form `ddbarForm E u y` is stated on the tangent space of `E` at `y`, with values in the
  -- trivial bundle; these are `E` and `ℝ` by definition. This is why `E`, `F` and `β` are given
  -- here, and why `heq` is applied as a term in the last step.
  have heq : Filter.EventuallyEq (β := E [⋀^Fin 2]→L[ℝ] ℝ) (𝓝 z) (ddbarForm E u)
      (extDeriv fun y ↦
        ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (negHalfCompI (fderiv ℝ u y))) := by
    filter_upwards [(hu.of_le (m := 2) (by norm_num)).eventually (by simp)] with y hy
    exact ddbarForm_eq_extDeriv hy
  have h : ContDiffAt ℝ 2 (fun y ↦
      ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (negHalfCompI (fderiv ℝ u y))) z :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).contDiff.contDiffAt.comp z
      (negHalfCompI.contDiff.contDiffAt.comp z (hu.fderiv_right (by norm_num)))
  exact heq.extDeriv_eq.trans (extDeriv_extDeriv_apply h (by simp))

/-- **`i∂∂bar |z|² = 2ω`.** On a complex inner product space,
`(i∂∂bar |z|²)(v, w) = 2·Im ⟪v, w⟫`, twice the standard Kähler form `Im ⟪v, w⟫`. -/
theorem ddbarForm_norm_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (z v w : V) :
    ddbarForm V (fun y ↦ ‖y‖ ^ 2) z ![v, w] = 2 * (inner ℂ v w).im := by
  rw [ddbarForm_modelSpace_apply, leviForm_norm_sq, innerₛₗ_apply_apply, innerₛₗ_apply_apply,
    ← inner_conj_symm v w, conj_im]
  ring

end TauCeti
