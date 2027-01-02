/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
-- Private: the degree-one section API, the derivatives of the squared norm and of its
-- logarithm, the square-zero property of the exterior derivative and the values of constant smooth
-- maps are used only inside proofs.
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.SpecialFunctions.Log.NormSq
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Geometry.Manifold.DifferentialForm.Squared

/-!
# Logarithmic derivatives of nonvanishing complex functions

The logarithmic derivative of a complex function `u` on a manifold is the complex-valued `1`-form
`dlog u = u⁻¹ du` (`TauCeti.mlogDeriv`). Where `u` does not vanish it is locally the differential
of a branch of `log u`, so it is closed (`TauCeti.mextDeriv_mlogDeriv`) and as regular as `du`
(`TauCeti.isSmoothForm_mlogDeriv`). The logarithmic derivative turns products into sums
(`TauCeti.mlogDeriv_mul`) and is the differential of the exponent on exponentials
(`TauCeti.mlogDeriv_exp`). A primitive `g` of `dlog u` differs locally from a branch of `log u` by
an additive constant: `u exp (-g)` is locally constant
(`TauCeti.IsPrimitiveOn.eventually_mul_exp_neg_eq`). A function of modulus one, a `U(1)` gauge
transformation, has an imaginary logarithmic derivative (`TauCeti.re_mlogDeriv_apply_eq_zero`).
Conversely, a differentiable function with imaginary logarithmic derivative has locally constant
modulus (`TauCeti.isLocallyConstant_norm_of_re_mlogDeriv_apply_eq_zero`), so constant modulus on a
connected manifold (`TauCeti.norm_eq_of_re_mlogDeriv_apply_eq_zero`). On a connected manifold the
nowhere-vanishing functions with vanishing logarithmic derivative are the constants
(`TauCeti.mlogDeriv_eq_zero_iff_eq_const`), in particular among smooth circle-valued maps
(`TauCeti.mlogDeriv_coe_eq_zero_iff`).

For a nowhere vanishing smooth function `u`, `dlog u` and the function `log |u|²` are smooth forms
(`TauCeti.SmoothForm.mlogDeriv`, `TauCeti.SmoothForm.logNormSq`), related by
`d log |u|² = dlog u + conj (dlog u)`.

The periods of `dlog u` and the construction of `u` from a closed form with periods in `2πiℤ` are
in `TauCeti.Geometry.Manifold.DeRham.LogDeriv`.

## Main declarations

* `TauCeti.mlogDeriv I u`: the logarithmic derivative `dlog u = u⁻¹ du`, with
  `TauCeti.mlogDeriv_def` and `TauCeti.mlogDeriv_apply`.
* `TauCeti.mlogDeriv_eq_of_eventuallyEq_mul_exp`: near a point, if `u = c exp g` then
  `dlog u = dg` there.
* `TauCeti.isSmoothForm_mlogDeriv`: `dlog u` is a `C^n` form for a nowhere-vanishing `C^(n+1)`
  function `u`; `TauCeti.contMDiffAt_mlogDeriv` is the pointwise statement at a point where `u`
  does not vanish.
* `TauCeti.mextDeriv_mlogDeriv`: `dlog u` is closed for a nowhere-vanishing `C²` function `u`;
  `TauCeti.mextDeriv_mlogDeriv_apply` is the pointwise statement at a point where `u` does not
  vanish.
* `TauCeti.mlogDeriv_eq_zero_iff`: where `u` does not vanish, `dlog u` vanishes exactly when `du`
  does; `TauCeti.mlogDeriv_const`: constants have vanishing logarithmic derivative.
* `TauCeti.mlogDeriv_mul`, `TauCeti.mlogDeriv_inv`, `TauCeti.mpullback_mlogDeriv`: `dlog` turns
  products into sums and inverses into negatives, and is natural.
* `TauCeti.mextDeriv_ofFunction_log_norm_sq`: `d log |u|² = dlog u + conj (dlog u)` at a point where
  `u` is differentiable.
* `TauCeti.mlogDeriv_eq_zero_iff_eq_const`: on a connected manifold the kernel of `dlog` on
  nowhere-vanishing functions is the constants.
* `TauCeti.IsPrimitiveOn.eventually_mul_exp_neg_eq`: for a primitive `g` of `dlog u`, the
  function `u exp (-g)` is locally constant.
* `TauCeti.re_mlogDeriv_apply_eq_zero`: functions of modulus one have imaginary logarithmic
  derivatives.
* `TauCeti.isLocallyConstant_norm_of_re_mlogDeriv_apply_eq_zero`,
  `TauCeti.norm_eq_of_re_mlogDeriv_apply_eq_zero`: an imaginary logarithmic derivative forces
  locally constant modulus.
* `TauCeti.SmoothForm.mlogDeriv`, `TauCeti.SmoothForm.logNormSq`: the smooth `1`-form `dlog u` and
  the smooth `0`-form `log |u|²` of a nowhere vanishing smooth function `u`. Both turn products into
  sums (`TauCeti.SmoothForm.mlogDeriv_mul`, `TauCeti.SmoothForm.logNormSq_mul`) and inverses into
  negatives (`TauCeti.SmoothForm.mlogDeriv_inv`, `TauCeti.SmoothForm.logNormSq_inv`), and are
  natural (`TauCeti.SmoothForm.mpullback_mlogDeriv`, `TauCeti.SmoothForm.mpullback_logNormSq`).
* `TauCeti.SmoothForm.mextDerivₗ_logNormSq`: `d log |u|² = dlog u + conj (dlog u)`.
* `ContMDiffMap.isSmoothForm_mlogDeriv_coe`, `ContMDiffMap.mextDeriv_mlogDeriv_coe`: `dlog` of a
  smooth circle-valued map is a smooth closed form.
* `ContMDiffMap.mlogDeriv_coe_mul`, `TauCeti.mlogDeriv_coe_eq_zero_iff`: `dlog` on smooth
  circle-valued maps turns products into sums, and its kernel is the constants.
* `ContMDiffMap.circleLogDeriv u`: the real logarithmic derivative `-i dlog u` of a smooth
  circle-valued map, a closed real `1`-form (`ContMDiffMap.mextDeriv_circleLogDeriv`) with
  `dlog u = i circleLogDeriv u`; it turns products into sums, its kernel on a connected manifold is
  the constants, `circleLogDeriv (exp (i f)) = df` for the map `ContMDiffMap.circleExp f`
  (`ContMDiffMap.circleLogDeriv_circleExp`), it vanishes on constant maps
  (`ContMDiffMap.circleLogDeriv_const`), and it is natural: `λ_{u ∘ f} = f^* λ_u`
  (`ContMDiffMap.circleLogDeriv_comp`).

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996 (the gauge group of
  circle-valued maps and its logarithmic derivatives).
-/

public section

noncomputable section

open Set Filter Complex
open scoped Manifold Topology ComplexConjugate ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The logarithmic derivative -/

variable (I) in
/-- The **logarithmic derivative** `dlog u = u⁻¹ du` of a complex function `u` on a manifold, a
complex-valued `1`-form. It is meaningful where `u` does not vanish. -/
def mlogDeriv (u : M → ℂ) : RoughForm I M ℂ 1 :=
  fun x ↦ (u x)⁻¹ • mextDeriv (RoughForm.ofFunction I u) x

/-- The logarithmic derivative is `u⁻¹` times the differential of `u`. -/
theorem mlogDeriv_def (u : M → ℂ) (x : M) :
    mlogDeriv I u x = (u x)⁻¹ • mextDeriv (RoughForm.ofFunction I u) x :=
  (rfl)

/-- The logarithmic derivative on a tangent vector `v` is `u⁻¹ du(v)`. -/
@[simp]
theorem mlogDeriv_apply (u : M → ℂ) (x : M) (v : Fin 1 → TangentSpace I x) :
    mlogDeriv I u x v = (u x)⁻¹ * mvfderiv I u x (v 0) := by
  simp only [mlogDeriv, _root_.smul_apply, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, smul_eq_mul]

/-- Near `x`, if `u = c exp g` with `c ≠ 0` and `g` differentiable at `x`, then `dlog u = dg`
at `x`. -/
theorem mlogDeriv_eq_of_eventuallyEq_mul_exp {u g : M → ℂ} {x : M} {c : ℂ} (hc : c ≠ 0)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) (hug : ∀ᶠ y in 𝓝 x, u y = c * exp (g y)) :
    mlogDeriv I u x = mextDeriv (RoughForm.ofFunction I g) x := by
  have hux : u x = c * exp (g x) := hug.self_of_nhds
  have hφ := ((hasDerivAt_exp (g x)).const_mul c).hasFDerivAt.restrictScalars ℝ
  have hu : mvfderiv I u x = mvfderiv I ((fun z ↦ c * exp z) ∘ g) x :=
    Filter.EventuallyEq.mvfderiv_eq hug
  ext v
  rw [mlogDeriv_apply, hu,
    mvfderiv_comp_apply_of_differentiableAt hφ.differentiableAt hg, hφ.fderiv, hux,
    mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  field_simp [hc]

/-- The logarithmic derivative of `exp g` is the differential of `g`. -/
@[simp]
theorem mlogDeriv_exp {g : M → ℂ} {x : M} (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) :
    mlogDeriv I (fun y ↦ exp (g y)) x = mextDeriv (RoughForm.ofFunction I g) x :=
  mlogDeriv_eq_of_eventuallyEq_mul_exp one_ne_zero hg
    (Eventually.of_forall fun _ ↦ (one_mul _).symm)

/-- The logarithmic derivative of a constant function vanishes. -/
@[simp]
theorem mlogDeriv_const (c : ℂ) : mlogDeriv I (fun _ : M ↦ c) = 0 := by
  funext x
  ext v
  simp [mvfderiv_eq_zero_iff.mpr (mfderiv_const ..)]

/-- Where `u` does not vanish, `dlog u` vanishes exactly when the differential of `u` does. -/
theorem mlogDeriv_eq_zero_iff {u : M → ℂ} {x : M} (hx : u x ≠ 0) :
    mlogDeriv I u x = 0 ↔ mfderiv I 𝓘(ℝ, ℂ) u x = 0 := by
  rw [← mvfderiv_eq_zero_iff]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun t ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (fun φ ↦ φ fun _ ↦ t) h
    simp only [mlogDeriv_apply] at h'
    simpa using (mul_eq_zero.mp h').resolve_left (inv_ne_zero hx)
  · ext v
    simp [h]

/-- **The kernel of `dlog` is the constants.** On a preconnected manifold, a differentiable
nowhere-vanishing complex function has vanishing logarithmic derivative exactly when it is
constant. -/
theorem mlogDeriv_eq_zero_iff_eq_const [IsManifold I 1 M] [PreconnectedSpace M] {u : M → ℂ}
    (hu : MDifferentiable I 𝓘(ℝ, ℂ) u) (hu₀ : ∀ x, u x ≠ 0) :
    mlogDeriv I u = 0 ↔ ∃ c, ∀ x, u x = c := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ by simp [funext hc]⟩
  have hd (x : M) : mfderiv I 𝓘(ℝ, ℂ) u x = 0 := (mlogDeriv_eq_zero_iff (hu₀ x)).mp (congrFun h x)
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, isEmptyElim⟩
  · exact ⟨u x₀, fun x ↦ MDifferentiable.apply_eq_of_mfderiv_eq_zero hu hd x x₀⟩

/-- **The logarithmic derivative turns products into sums.** -/
theorem mlogDeriv_mul {u v : M → ℂ} {x : M} (hu : MDifferentiableAt I 𝓘(ℝ, ℂ) u x)
    (hv : MDifferentiableAt I 𝓘(ℝ, ℂ) v x) (hux : u x ≠ 0) (hvx : v x ≠ 0) :
    mlogDeriv I (u * v) x = mlogDeriv I u x + mlogDeriv I v x := by
  ext w
  -- The product rule `d(uv) = u dv + v du`, evaluated on the tangent vector.
  have hd : mvfderiv I (u * v) x (w 0) =
      u x * mvfderiv I v x (w 0) + v x * mvfderiv I u x (w 0) := by
    simp only [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      (hu.hasMFDerivAt.mul hv.hasMFDerivAt).mfderiv]
    -- The sum of scalar multiples of linear maps is evaluated pointwise; the evaluation lemmas do
    -- not fire because the maps are typed into the tangent space of `ℂ`, which is `ℂ` itself.
    rfl
  rw [_root_.add_apply, mlogDeriv_apply, mlogDeriv_apply, mlogDeriv_apply, hd,
    Pi.mul_apply]
  field_simp
  ring

/-- The logarithmic derivative of `u⁻¹` is the negative of that of `u`. Both vanish where `u`
vanishes or is not differentiable. -/
@[simp]
theorem mlogDeriv_inv (u : M → ℂ) : mlogDeriv I u⁻¹ = -mlogDeriv I u := by
  funext x
  ext w
  rw [Pi.neg_apply, _root_.neg_apply, mlogDeriv_apply, mlogDeriv_apply, Pi.inv_apply, inv_inv]
  by_cases hx : u x = 0
  · simp [hx]
  have hinv {z : ℂ} (hz : z ≠ 0) := (hasFDerivAt_inv hz).restrictScalars ℝ
  by_cases hu : MDifferentiableAt I 𝓘(ℝ, ℂ) u x
  · have h := mvfderiv_comp_apply_of_differentiableAt (hinv hx).differentiableAt hu (w 0)
    rw [(hinv hx).fderiv, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Function.comp_def] at h
    rw [Pi.inv_def, h]
    field_simp
  · have hu' : ¬MDifferentiableAt I 𝓘(ℝ, ℂ) u⁻¹ x := fun h ↦ hu <| by
      have hx' : u⁻¹ x ≠ 0 := inv_ne_zero hx
      simpa only [Function.comp_def, Pi.inv_apply, inv_inv] using
        (hinv hx').differentiableAt.comp_mdifferentiableAt h
    simp [mvfderiv_zero_of_not_mdifferentiableAt hu, mvfderiv_zero_of_not_mdifferentiableAt hu']

/-- The differential of `log |u|²` is the sum of `dlog u` and its conjugate, at every point where
`u` is differentiable. Both sides vanish where `u` does. -/
theorem mextDeriv_ofFunction_log_norm_sq {u : M → ℂ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ, ℂ) u x) :
    mextDeriv (RoughForm.ofFunction I fun y ↦ (Real.log (‖u y‖ ^ 2) : ℂ)) x =
      mlogDeriv I u x + RoughForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (mlogDeriv I u) x := by
  ext w
  rw [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    _root_.add_apply, RoughForm.mapCoeff_apply, mlogDeriv_apply]
  by_cases hx : u x = 0
  · suffices h : mvfderiv I (fun y ↦ (Real.log (‖u y‖ ^ 2) : ℂ)) x = 0 by
      rw [h]
      simp [hx]
    by_cases hd : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ (Real.log (‖u y‖ ^ 2) : ℂ)) x
    swap
    · exact mvfderiv_zero_of_not_mdifferentiableAt hd
    -- If `log |u|²` is continuous at the zero `x` of `u`, then `u = 0` near `x`.
    have hlog : ∀ᶠ y in 𝓝 x, -1 < Real.log (‖u y‖ ^ 2) := by
      have h : Tendsto (fun y ↦ Real.log (‖u y‖ ^ 2)) (𝓝 x) (𝓝 0) := by
        simpa [Function.comp_def, hx] using
          (continuous_re.continuousAt.comp hd.continuousAt).tendsto
      exact h.eventually_const_lt (by norm_num)
    have hsmall : ∀ᶠ y in 𝓝 x, ‖u y‖ ^ 2 < Real.exp (-1) := by
      have h : Tendsto (fun y ↦ ‖u y‖ ^ 2) (𝓝 x) (𝓝 0) := by
        simpa [hx] using hu.continuousAt.tendsto.norm.pow 2
      exact h.eventually_lt_const (Real.exp_pos _)
    have h0 : (fun y ↦ (Real.log (‖u y‖ ^ 2) : ℂ)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hlog, hsmall] with y hy hy'
      by_contra hne
      have hpos : 0 < ‖u y‖ ^ 2 := (sq_nonneg _).lt_of_ne fun h ↦ hne (by simp [← h])
      exact hy.not_ge ((Real.log_lt_iff_lt_exp hpos).2 hy').le
    rw [h0.mvfderiv_eq, mvfderiv_eq_zero_iff.2 (mfderiv_const ..)]
  have hL := hasFDerivAt_ofReal_log_norm_sq hx
  have h := mvfderiv_comp_apply_of_differentiableAt hL.differentiableAt hu (w 0)
  rw [hL.fderiv, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', Function.comp_def] at h
  exact h

/-- The logarithmic derivative is natural: the pullback of `dlog u` along `f` is `dlog (u ∘ f)`. -/
theorem mpullback_mlogDeriv {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {u : M → ℂ} {f : N → M} {x : N} (hu : MDifferentiableAt I 𝓘(ℝ, ℂ) u (f x))
    (hf : MDifferentiableAt I' I f x) :
    mpullback I' I f (mlogDeriv I u) x = mlogDeriv I' (u ∘ f) x := by
  ext w
  rw [mpullback_apply, mlogDeriv_apply, mlogDeriv_apply, mvfderiv_comp_apply x hu hf,
    Function.comp_apply]

/-- Near a point `x` where it does not vanish, a `C^n` complex function `u` is `u x` times the
exponential of a `C^n` function `g`, the branch `log (u / u x)` on the open set where `u / u x`
lies in the slit plane, intersected with a neighborhood on which `u` is `C^n`. Here `n ≠ ∞`
so pointwise regularity extends to such a neighborhood. There `dlog u` is the exterior derivative
of `g` within that set. -/
private theorem exists_mlogDeriv_eq_mextDerivWithin {n : WithTop ℕ∞} [IsManifold I n M]
    (hn : n ≠ 0) (hn' : n ≠ ∞) {u : M → ℂ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ, ℂ) n u x) (hx : u x ≠ 0) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∃ g : M → ℂ, (∀ y ∈ V, ContMDiffAt I 𝓘(ℝ, ℂ) n g y) ∧
      (∀ y ∈ V, u y = u x * exp (g y)) ∧
      ∀ y ∈ V, mlogDeriv I u y = mextDerivWithin (RoughForm.ofFunction I g) V y := by
  obtain ⟨U, hxU, huU⟩ := (contMDiffAt_iff_contMDiffOn_nhds hn').mp hu
  obtain ⟨W, hWU, hW, hxW⟩ := mem_nhds_iff.mp hxU
  have huW (y : M) (hy : y ∈ W) : ContMDiffAt I 𝓘(ℝ, ℂ) n u y :=
    (huU y (hWU hy)).contMDiffAt (mem_of_superset (hW.mem_nhds hy) hWU)
  set V := W ∩ (fun y ↦ u y / u x) ⁻¹' slitPlane with hV_def
  have hV : IsOpen V :=
    ((huU.continuousOn.mono hWU).div_const _).isOpen_inter_preimage hW isOpen_slitPlane
  have hg (y : M) (hy : y ∈ V) : ContMDiffAt I 𝓘(ℝ, ℂ) n (fun z ↦ log (u z / u x)) y :=
    (((contDiffAt_log hy.2).comp (u y) (contDiffAt_id.div_const (u x))).restrict_scalars ℝ)
      |>.comp_contMDiffAt (huW y hy.1)
  have hug (y : M) (hy : y ∈ V) : u y = u x * exp (log (u y / u x)) := by
    rw [exp_log (slitPlane_ne_zero hy.2), mul_div_cancel₀ _ hx]
  refine ⟨V, hV, by simp [hV_def, hxW, div_self hx], _, hg, hug, fun y hy ↦ ?_⟩
  rw [mextDerivWithin_of_isOpen hV hy]
  exact mlogDeriv_eq_of_eventuallyEq_mul_exp hx ((hg y hy).mdifferentiableAt hn)
    (eventually_of_mem (hV.mem_nhds hy) hug)

section Regularity

variable [IsManifold I 1 M]

/-- If `u` is `C^(n+1)` at a point where it does not vanish, its logarithmic derivative is a
`C^n` section of the bundle of `1`-forms at that point. -/
theorem contMDiffAt_mlogDeriv {n : WithTop ℕ∞} {u : M → ℂ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ, ℂ) (n + 1) u x) (hx : u x ≠ 0) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℂ)) n
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℂ) y (mlogDeriv I u y)) x := by
  have hlog (y : M) : mlogDeriv I u y =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℂ (0 : Fin 1)
        ((u y)⁻¹ • mvfderiv I u y) := by
    ext v
    simp only [mlogDeriv_apply, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      smul_apply, smul_eq_mul]
  simp_rw [hlog]
  rw [contMDiffAt_ofSubsingleton_iff]
  have hd := hu.contMDiffAt_totalSpaceMk_mvfderiv
  rw [contMDiffAt_hom_bundle] at hd ⊢
  -- Complex scalar multiplication is smooth over ℝ and commutes with these coordinates.
  simp_rw [ContinuousLinearMap.inCoordinates_smul]
  exact ⟨contMDiffAt_id, contDiff_smul.comp_contMDiffAt
    (((contDiffAt_inv ℝ hx).comp_contMDiffAt hu.of_succ).prodMk_space hd.2)⟩

/-- The logarithmic derivative of a nowhere-vanishing `C^(n+1)` function is a `C^n` form. -/
theorem isSmoothForm_mlogDeriv {n : WithTop ℕ∞} {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) (n + 1) u)
    (hu₀ : ∀ x, u x ≠ 0) : IsSmoothForm I n (mlogDeriv I u) :=
  (isSmoothForm_def n _).mpr fun x ↦ contMDiffAt_mlogDeriv (hu x) (hu₀ x)

variable [IsManifold I 2 M]

/-- If `u` is `C²` at a point where it does not vanish, its logarithmic derivative is closed
at that point. -/
@[simp]
theorem mextDeriv_mlogDeriv_apply {u : M → ℂ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ, ℂ) 2 u x) (hx : u x ≠ 0) :
    mextDeriv (mlogDeriv I u) x = 0 := by
  obtain ⟨V, hV, hxV, g, hg, -, hdg⟩ :=
    exists_mlogDeriv_eq_mextDerivWithin (by simp) (by simp) hu hx
  rw [mextDeriv_congr_of_eventuallyEq (eventually_of_mem (hV.mem_nhds hxV) hdg),
    ← mextDerivWithin_of_isOpen hV hxV]
  exact mextDerivWithin_mextDerivWithin _
    (fun y hy ↦ (contMDiffAt_ofFunction_iff.mpr (hg y hy)).contMDiffWithinAt) hV.uniqueMDiffOn
    (hV.interior_eq.symm ▸ subset_closure) hxV

/-- **The logarithmic derivative is closed**: `d (dlog u) = 0` for a nowhere-vanishing `C²`
function `u`. -/
@[simp]
theorem mextDeriv_mlogDeriv {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u) (hu₀ : ∀ x, u x ≠ 0) :
    mextDeriv (mlogDeriv I u) = 0 :=
  funext fun x ↦ mextDeriv_mlogDeriv_apply (hu x) (hu₀ x)

end Regularity

/-! ### Primitives of logarithmic derivatives -/

/-- **Primitives of `dlog u` are branches of `log u` up to additive constants.** Near each
point `x` of an open set `U` on which `g` is a primitive of `dlog u`, for a differentiable `u`
vanishing nowhere on `U`, `u exp (-g)` is constant. -/
theorem IsPrimitiveOn.eventually_mul_exp_neg_eq [IsManifold I 1 M] {u g : M → ℂ} {U : Set M}
    (hg : IsPrimitiveOn (mlogDeriv I u) g U) (hu : MDifferentiableOn I 𝓘(ℝ, ℂ) u U)
    (hu₀ : ∀ y ∈ U, u y ≠ 0) {x : M} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, u y * exp (-g y) = u x * exp (-g x) := by
  have hg' := hg.const_smul (-1)
  set w : M → ℂ := u * fun y ↦ exp (((-1 : ℝ) • g) y) with hw_def
  have hgy (y : M) (hy : y ∈ U) : MDifferentiableAt I 𝓘(ℝ, ℂ) ((-1 : ℝ) • g) y :=
    (hg'.mdifferentiableOn y hy).mdifferentiableAt (hg.isOpen.mem_nhds hy)
  have huy (y : M) (hy : y ∈ U) : MDifferentiableAt I 𝓘(ℝ, ℂ) u y :=
    (hu y hy).mdifferentiableAt (hg.isOpen.mem_nhds hy)
  have hey (y : M) (hy : y ∈ U) :
      MDifferentiableAt I 𝓘(ℝ, ℂ) (fun z ↦ exp (((-1 : ℝ) • g) z)) y :=
    ((Complex.hasDerivAt_exp _).differentiableAt.restrictScalars ℝ).comp_mdifferentiableAt
      (hgy y hy)
  -- `dlog w = dlog u - dg` vanishes on `U`, so `w` has zero differential there.
  have hzero (y : M) (hy : y ∈ U) : mfderiv I 𝓘(ℝ, ℂ) w y = 0 := by
    have hd : mlogDeriv I w y = 0 := by
      rw [hw_def, mlogDeriv_mul (huy y hy) (hey y hy) (hu₀ y hy) (exp_ne_zero _),
        mlogDeriv_exp (hgy y hy), hg'.mextDeriv_eq y hy]
      ext v
      simp
    exact (mlogDeriv_eq_zero_iff (u := w) (mul_ne_zero (hu₀ y hy) (exp_ne_zero _))).mp hd
  have hwd : MDifferentiableOn I 𝓘(ℝ, ℂ) w U := fun y hy ↦
    ((huy y hy).mul (hey y hy)).mdifferentiableWithinAt
  filter_upwards [hwd.eventuallyEq_const_of_mfderiv_eq_zero hg.isOpen hzero hx] with y hy
  simpa [w, neg_one_smul] using hy

/-! ### Logarithmic derivatives of circle-valued functions -/

/-- **The logarithmic derivative of a circle-valued function is imaginary.** If `u` has modulus
one near `x` and is differentiable at `x`, then `dlog u` is imaginary at `x`. -/
theorem re_mlogDeriv_apply_eq_zero {u : M → ℂ} {x : M} (hu : MDifferentiableAt I 𝓘(ℝ, ℂ) u x)
    (hu₁ : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1) (v : Fin 1 → TangentSpace I x) :
    (mlogDeriv I u x v).re = 0 := by
  have hux : ‖u x‖ = 1 := hu₁.self_of_nhds
  have hx : u x ≠ 0 := norm_ne_zero_iff.mp (hux.symm ▸ one_ne_zero)
  have h1 : u x / u x ∈ slitPlane := by rw [div_self hx]; exact one_mem_slitPlane
  -- Near `x`, `u = u x * exp g` for the branch `g = log (u / u x)`, which is imaginary.
  set g : M → ℂ := fun y ↦ log (u y / u x) with hg_def
  have hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x :=
    ((((differentiableAt_id (x := u x)).div_const (u x)).clog h1).restrictScalars ℝ)
      |>.comp_mdifferentiableAt hu
  have hug : ∀ᶠ y in 𝓝 x, u y = u x * exp (g y) := by
    filter_upwards [(hu.continuousAt.div_const (u x)).preimage_mem_nhds
      (isOpen_slitPlane.mem_nhds h1)] with y hy
    rw [hg_def, exp_log (slitPlane_ne_zero hy), mul_div_cancel₀ _ hx]
  have hre : (Complex.reCLM ∘ g) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hug, hu₁] with y hy hy₁
    have h := congrArg norm hy
    rw [norm_mul, hy₁, hux, one_mul, norm_exp] at h
    simpa using (Real.exp_eq_one_iff _).mp h.symm
  rw [mlogDeriv_eq_of_eventuallyEq_mul_exp hx hg hug, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  have h := Complex.reCLM.mvfderiv_comp_apply hg (v 0)
  have h0 : mvfderiv I (fun _ : M ↦ (0 : ℝ)) x = 0 := mvfderiv_eq_zero_iff.mpr (mfderiv_const ..)
  rw [hre.mvfderiv_eq, h0, Complex.reCLM_apply] at h
  simpa using h.symm

/-- **A function with imaginary logarithmic derivative has locally constant modulus**, for a
differentiable `u`, including near its zeros. -/
theorem isLocallyConstant_norm_of_re_mlogDeriv_apply_eq_zero [IsManifold I 1 M] {u : M → ℂ}
    (hu : MDifferentiable I 𝓘(ℝ, ℂ) u) (hre : ∀ x v, (mlogDeriv I u x v).re = 0) :
    IsLocallyConstant fun x ↦ ‖u x‖ := by
  -- The differential `2 Re (du * conj u)` of `‖u‖²` is `2 ‖u‖² Re (dlog u)`, which vanishes;
  -- this also holds at the zeros of `u`.
  have hsq := (contDiff_norm_sq ℝ (E := ℂ) (n := 1)).differentiable one_ne_zero
  have hd (x : M) : mfderiv I 𝓘(ℝ, ℝ) (fun y ↦ ‖u y‖ ^ 2) x = 0 := by
    rw [← mvfderiv_eq_zero_iff]
    ext w
    have h : mvfderiv I u x w * conj (u x) = normSq (u x) * mlogDeriv I u x fun _ ↦ w := by
      rw [mlogDeriv_apply, ← mul_conj]
      rcases eq_or_ne (u x) 0 with hx | hx
      · simp only [hx, map_zero, inv_zero, zero_mul]
        exact mul_zero (M₀ := ℂ) _
      · field_simp
    have hc := mvfderiv_comp_apply_of_differentiableAt (hsq (u x)) (hu x) w
    rw [Function.comp_def] at hc
    rw [hc, fderiv_norm_sq_apply, smul_apply, innerSL_apply_apply, Complex.inner, h,
      re_ofReal_mul, hre, mul_zero, smul_zero, zero_apply]
  have hloc := MDifferentiable.isLocallyConstant_of_mfderiv_eq_zero
    (fun x ↦ (hsq (u x)).comp_mdifferentiableAt (hu x)) hd
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hloc x] with y hy
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hy

/-- **A function with imaginary logarithmic derivative has constant modulus** on a connected
manifold. -/
theorem norm_eq_of_re_mlogDeriv_apply_eq_zero [IsManifold I 1 M] [PreconnectedSpace M]
    {u : M → ℂ} (hu : MDifferentiable I 𝓘(ℝ, ℂ) u)
    (hre : ∀ x v, (mlogDeriv I u x v).re = 0) (x y : M) : ‖u x‖ = ‖u y‖ :=
  (isLocallyConstant_norm_of_re_mlogDeriv_apply_eq_zero hu hre).apply_eq_of_preconnectedSpace x y

/-! ### The smooth forms `dlog u` and `log |u|²` -/

namespace SmoothForm

section LogDeriv

variable {u v : M → ℂ}

section C1

variable [IsManifold I 1 M]

/-- The logarithmic derivative `dlog u = u⁻¹ du` of a nowhere vanishing smooth complex function, as
a smooth `1`-form. -/
def mlogDeriv (u : M → ℂ) (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    SmoothForm I M ℂ 1 :=
  ⟨TauCeti.mlogDeriv I u,
    (isSmoothForm_mlogDeriv (n := ∞) (by simpa using hu) hu₀).mem_smoothBundleForms⟩

/-- The rough form underlying `dlog u` is the logarithmic derivative of `u`. -/
@[simp]
theorem coe_mlogDeriv (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    (mlogDeriv u hu hu₀).val = TauCeti.mlogDeriv I u :=
  (rfl)

/-- The function `log |u|²` of a nowhere vanishing smooth complex function `u`, as a smooth
complex-valued `0`-form. -/
def logNormSq (u : M → ℂ) (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    SmoothForm I M ℂ 0 :=
  ofFunction ⟨fun x ↦ (Real.log (‖u x‖ ^ 2) : ℂ), fun x ↦
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (contDiffAt_id.log_norm_sq ℝ (hu₀ x))).contMDiffAt.comp x (hu x)⟩

/-- The rough form underlying the `0`-form `log |u|²` is that of the function `log |u|²`. -/
@[simp]
theorem coe_logNormSq (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    (logNormSq u hu hu₀).val = RoughForm.ofFunction I fun x ↦ (Real.log (‖u x‖ ^ 2) : ℂ) := by
  rw [logNormSq]
  exact coe_ofFunction _

/-- The logarithmic derivative turns products into sums. -/
theorem mlogDeriv_mul (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0)
    (hv : ContMDiff I 𝓘(ℝ, ℂ) ∞ v) (hv₀ : ∀ x, v x ≠ 0) :
    mlogDeriv (u * v) (hu.mul hv) (fun x ↦ mul_ne_zero (hu₀ x) (hv₀ x)) =
      mlogDeriv u hu hu₀ + mlogDeriv v hv hv₀ :=
  Subtype.ext <| funext fun x ↦ by
    rw [Submodule.coe_add, Pi.add_apply, coe_mlogDeriv, coe_mlogDeriv, coe_mlogDeriv,
      TauCeti.mlogDeriv_mul (hu.mdifferentiable (by simp) x) (hv.mdifferentiable (by simp) x)
        (hu₀ x) (hv₀ x)]

/-- Nonzero constants have vanishing logarithmic derivative. -/
@[simp]
theorem mlogDeriv_const {c : ℂ} (hc : c ≠ 0) :
    mlogDeriv (I := I) (fun _ : M ↦ c) contMDiff_const (fun _ ↦ hc) = 0 :=
  Subtype.ext <| by rw [coe_mlogDeriv, TauCeti.mlogDeriv_const, ZeroMemClass.coe_zero]

/-- The logarithmic derivative of `u⁻¹` is the negative of that of `u`. -/
@[simp]
theorem mlogDeriv_inv (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    mlogDeriv u⁻¹ ((contDiffOn_inv ℝ).contMDiffOn.comp_contMDiff hu hu₀)
      (fun x ↦ inv_ne_zero (hu₀ x)) = -mlogDeriv u hu hu₀ :=
  Subtype.ext <| by
    rw [coe_mlogDeriv, TauCeti.mlogDeriv_inv, NegMemClass.coe_neg, coe_mlogDeriv]

/-- The function `log |u|²` turns products into sums. -/
theorem logNormSq_mul (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0)
    (hv : ContMDiff I 𝓘(ℝ, ℂ) ∞ v) (hv₀ : ∀ x, v x ≠ 0) :
    logNormSq (u * v) (hu.mul hv) (fun x ↦ mul_ne_zero (hu₀ x) (hv₀ x)) =
      logNormSq u hu hu₀ + logNormSq v hv hv₀ :=
  SmoothBundleForm.ext fun x w ↦ by
    simp [RoughForm.ofFunction_apply, mul_pow, Real.log_mul, hu₀ x, hv₀ x]

/-- The function `log |u⁻¹|²` is the negative of `log |u|²`. -/
@[simp]
theorem logNormSq_inv (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    logNormSq u⁻¹ ((contDiffOn_inv ℝ).contMDiffOn.comp_contMDiff hu hu₀)
      (fun x ↦ inv_ne_zero (hu₀ x)) = -logNormSq u hu hu₀ :=
  SmoothBundleForm.ext fun x w ↦ by simp [RoughForm.ofFunction_apply]

/-- The function `log |u|²` is real. -/
@[simp]
theorem mapCoeff_conj_logNormSq (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (logNormSq u hu hu₀) = logNormSq u hu hu₀ :=
  SmoothBundleForm.ext fun x w ↦ by
    rw [coe_mapCoeff, RoughForm.mapCoeff_apply, coe_logNormSq, RoughForm.ofFunction_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_ofReal]

end C1

section C2

variable [IsManifold I 2 M]

/-- The logarithmic derivative is closed. -/
@[simp]
theorem mextDerivₗ_mlogDeriv (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    mextDerivₗ I 1 (mlogDeriv u hu hu₀) = 0 :=
  Subtype.ext <| by
    rw [mextDerivₗ_apply, coe_mlogDeriv, mextDeriv_mlogDeriv (hu.of_le (by simp)) hu₀,
      ZeroMemClass.coe_zero]

/-- The differential of `log |u|²` is the sum of `dlog u` and its conjugate. -/
@[simp]
theorem mextDerivₗ_logNormSq (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    mextDerivₗ I 0 (logNormSq u hu hu₀) =
      mlogDeriv u hu hu₀ + mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (mlogDeriv u hu hu₀) :=
  Subtype.ext <| funext fun x ↦ by
    rw [mextDerivₗ_apply, coe_logNormSq,
      mextDeriv_ofFunction_log_norm_sq (hu.mdifferentiable (by simp) x), Submodule.coe_add,
      Pi.add_apply, coe_mapCoeff, coe_mlogDeriv]

end C2

section Pullback

variable [IsManifold I 1 M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
  {f : N → M}

/-- The pullback of `log |u|²` along `f` is `log |u ∘ f|²`. -/
@[simp]
theorem mpullback_logNormSq (hf : ContMDiff I' I ∞ f) (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u)
    (hu₀ : ∀ x, u x ≠ 0) : mpullback f hf (logNormSq u hu hu₀) =
      logNormSq (u ∘ f) (hu.comp hf) fun x ↦ hu₀ (f x) :=
  Subtype.ext <| by
    rw [coe_mpullback, coe_logNormSq, coe_logNormSq, TauCeti.mpullback_ofFunction]
    simp only [Function.comp_def]

/-- The pullback of `dlog u` along `f` is `dlog (u ∘ f)`. -/
@[simp]
theorem mpullback_mlogDeriv (hf : ContMDiff I' I ∞ f) (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u)
    (hu₀ : ∀ x, u x ≠ 0) : mpullback f hf (mlogDeriv u hu hu₀) =
      mlogDeriv (u ∘ f) (hu.comp hf) fun x ↦ hu₀ (f x) :=
  Subtype.ext <| funext fun x ↦ by
    rw [coe_mpullback, coe_mlogDeriv, coe_mlogDeriv,
      TauCeti.mpullback_mlogDeriv (hu.mdifferentiable (by simp) (f x))
        (hf.mdifferentiable (by simp) x)]

end Pullback

end LogDeriv

end SmoothForm

/-! ### Smooth circle-valued maps -/

section Circle

attribute [local instance] finrank_real_complex_fact'

/-- The complex values of a smooth circle-valued map form a smooth function. -/
theorem _root_.ContMDiffMap.contMDiff_coe_circle (u : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ (u x : ℂ) :=
  (contMDiff_coe_sphere.of_le le_top).comp u.contMDiff

/-- `dlog` turns products of smooth circle-valued maps into sums. -/
theorem _root_.ContMDiffMap.mlogDeriv_coe_mul (u v : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    mlogDeriv I (fun x ↦ ((u * v) x : ℂ)) =
      mlogDeriv I (fun x ↦ (u x : ℂ)) + mlogDeriv I (fun x ↦ (v x : ℂ)) := by
  funext x
  have hu := (u.contMDiff_coe_circle x).mdifferentiableAt (by simp)
  have hv := (v.contMDiff_coe_circle x).mdifferentiableAt (by simp)
  exact mlogDeriv_mul hu hv (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)

/-- `dlog u` is a smooth form for a smooth circle-valued map `u`. -/
theorem _root_.ContMDiffMap.isSmoothForm_mlogDeriv_coe [IsManifold I 1 M]
    (u : C^∞⟮I, M; 𝓡 1, Circle⟯) : IsSmoothForm I ∞ (mlogDeriv I fun x ↦ (u x : ℂ)) :=
  isSmoothForm_mlogDeriv (u.contMDiff_coe_circle.of_le (by simp)) fun x ↦ Circle.coe_ne_zero (u x)

/-- `dlog u` is closed for a smooth circle-valued map `u`. -/
theorem _root_.ContMDiffMap.mextDeriv_mlogDeriv_coe [IsManifold I 2 M]
    (u : C^∞⟮I, M; 𝓡 1, Circle⟯) : mextDeriv (mlogDeriv I fun x ↦ (u x : ℂ)) = 0 :=
  mextDeriv_mlogDeriv (u.contMDiff_coe_circle.of_le (by simp)) fun x ↦ Circle.coe_ne_zero (u x)

/-- **The kernel of `dlog` on circle-valued maps is the constants.** On a preconnected manifold, a
smooth circle-valued map has vanishing logarithmic derivative exactly when it is constant. -/
theorem mlogDeriv_coe_eq_zero_iff [IsManifold I 1 M] [PreconnectedSpace M]
    {u : C^∞⟮I, M; 𝓡 1, Circle⟯} :
    mlogDeriv I (fun x ↦ (u x : ℂ)) = 0 ↔ ∃ z : Circle, ∀ x, u x = z := by
  rw [mlogDeriv_eq_zero_iff_eq_const (u.contMDiff_coe_circle.mdifferentiable (by simp))
    fun x ↦ Circle.coe_ne_zero (u x)]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ⟨z, fun x ↦ by rw [hz]⟩⟩
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨1, isEmptyElim⟩
  · exact ⟨u x₀, fun x ↦ Circle.ext ((hc x).trans (hc x₀).symm)⟩

/-- The smooth circle-valued map `x ↦ exp (i f x)` of a smooth real function `f`. -/
def _root_.ContMDiffMap.circleExp (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; 𝓡 1, Circle⟯ :=
  ⟨fun x ↦ Circle.exp (f x), contMDiff_circleExp.comp f.contMDiff⟩

@[simp]
theorem _root_.ContMDiffMap.circleExp_apply (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    f.circleExp x = Circle.exp (f x) :=
  (rfl)

@[simp]
theorem _root_.ContMDiffMap.circleExp_add (f g : C^∞⟮I, M; ℝ⟯) :
    (f + g).circleExp = f.circleExp * g.circleExp := by
  ext x
  simp [Circle.exp_add]

@[simp]
theorem _root_.ContMDiffMap.circleExp_zero :
    (0 : C^∞⟮I, M; ℝ⟯).circleExp = 1 := by
  ext x
  simp

section C1

variable [IsManifold I 1 M]

/-- The **real logarithmic derivative** `-i dlog u = -i u⁻¹ du` of a smooth circle-valued map `u`,
a smooth real `1`-form: the imaginary part of the imaginary form `dlog u`, so that
`dlog u = i circleLogDeriv u` (`ContMDiffMap.mlogDeriv_coe_apply_eq_circleLogDeriv_mul_I`). For
`u = exp (i f)` it is `df` (`ContMDiffMap.circleLogDeriv_circleExp`). -/
def _root_.ContMDiffMap.circleLogDeriv (u : C^∞⟮I, M; 𝓡 1, Circle⟯) : SmoothForm I M ℝ 1 :=
  SmoothForm.mapCoeff Complex.imCLM
    (SmoothForm.mlogDeriv (fun x ↦ (u x : ℂ)) u.contMDiff_coe_circle fun _ ↦ Circle.coe_ne_zero _)

theorem _root_.ContMDiffMap.coe_circleLogDeriv (u : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    (u.circleLogDeriv : RoughForm I M ℝ 1) =
      RoughForm.mapCoeff Complex.imCLM (mlogDeriv I fun x ↦ (u x : ℂ)) := by
  rw [ContMDiffMap.circleLogDeriv, SmoothForm.coe_mapCoeff, SmoothForm.coe_mlogDeriv]

theorem _root_.ContMDiffMap.circleLogDeriv_apply (u : C^∞⟮I, M; 𝓡 1, Circle⟯) (x : M)
    (v : Fin 1 → TangentSpace I x) :
    u.circleLogDeriv.val x v = (mlogDeriv I (fun y ↦ (u y : ℂ)) x v).im := by
  rw [u.coe_circleLogDeriv, RoughForm.mapCoeff_apply, Complex.imCLM_apply]

/-- `dlog u` is `i` times the real logarithmic derivative of the circle-valued map `u`. -/
theorem _root_.ContMDiffMap.mlogDeriv_coe_apply_eq_circleLogDeriv_mul_I
    (u : C^∞⟮I, M; 𝓡 1, Circle⟯) (x : M) (v : Fin 1 → TangentSpace I x) :
    mlogDeriv I (fun y ↦ (u y : ℂ)) x v = u.circleLogDeriv.val x v * Complex.I := by
  have hre := re_mlogDeriv_apply_eq_zero ((u.contMDiff_coe_circle x).mdifferentiableAt (by simp))
    (Eventually.of_forall fun y ↦ Circle.norm_coe (u y)) v
  conv_lhs => rw [← Complex.re_add_im (mlogDeriv I (fun y ↦ (u y : ℂ)) x v)]
  rw [hre, Complex.ofReal_zero, zero_add, u.circleLogDeriv_apply]

/-- The real logarithmic derivative turns products of circle-valued maps into sums. -/
@[simp]
theorem _root_.ContMDiffMap.circleLogDeriv_mul (u v : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    (u * v).circleLogDeriv = u.circleLogDeriv + v.circleLogDeriv := by
  apply Subtype.ext
  ext x w
  simp only [Submodule.coe_add, Pi.add_apply, _root_.add_apply,
    ContMDiffMap.circleLogDeriv_apply, u.mlogDeriv_coe_mul v, Complex.add_im]

@[simp]
theorem _root_.ContMDiffMap.circleLogDeriv_one :
    (1 : C^∞⟮I, M; 𝓡 1, Circle⟯).circleLogDeriv = 0 := by
  apply Subtype.ext
  ext x w
  simp [ContMDiffMap.circleLogDeriv_apply]

@[simp]
theorem _root_.ContMDiffMap.circleLogDeriv_inv (u : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    u⁻¹.circleLogDeriv = -u.circleLogDeriv := by
  rw [eq_neg_iff_add_eq_zero, ← ContMDiffMap.circleLogDeriv_mul, inv_mul_cancel,
    ContMDiffMap.circleLogDeriv_one]

/-- **The kernel of the real logarithmic derivative is the constants.** On a preconnected manifold
a smooth circle-valued map has vanishing real logarithmic derivative exactly when it is
constant. -/
theorem _root_.ContMDiffMap.circleLogDeriv_eq_zero_iff [PreconnectedSpace M]
    {u : C^∞⟮I, M; 𝓡 1, Circle⟯} :
    u.circleLogDeriv = 0 ↔ ∃ z : Circle, ∀ x, u x = z := by
  rw [← mlogDeriv_coe_eq_zero_iff]
  refine ⟨fun h ↦ funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_,
    fun h ↦ Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_⟩
  · rw [u.mlogDeriv_coe_apply_eq_circleLogDeriv_mul_I, h]
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, FunLike.coe_zero,
      Complex.ofReal_zero, zero_mul]
  · rw [u.circleLogDeriv_apply, h]
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, FunLike.coe_zero,
      Complex.zero_im]

/-- A constant circle-valued map has vanishing real logarithmic derivative. -/
@[simp]
theorem _root_.ContMDiffMap.circleLogDeriv_const (z : Circle) :
    (ContMDiffMap.const z : C^∞⟮I, M; 𝓡 1, Circle⟯).circleLogDeriv = 0 := by
  apply Subtype.ext
  ext x v
  simp [ContMDiffMap.circleLogDeriv_apply]

/-- **The real logarithmic derivative is natural**: for a smooth map `f`, the real logarithmic
derivative of `u ∘ f` is the pullback along `f` of that of `u`. -/
@[simp]
theorem _root_.ContMDiffMap.circleLogDeriv_comp {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 1 M'] (u : C^∞⟮I, M; 𝓡 1, Circle⟯)
    (f : C^∞⟮I', M'; I, M⟯) :
    (u.comp f).circleLogDeriv = SmoothForm.mpullback f f.contMDiff u.circleLogDeriv := by
  have hcomp : (fun x ↦ (u.comp f x : ℂ)) = (fun y ↦ (u y : ℂ)) ∘ f :=
    funext fun x ↦ congrArg _ (u.comp_apply f x)
  simp only [ContMDiffMap.circleLogDeriv, hcomp]
  rw [SmoothForm.mpullback_mapCoeff, SmoothForm.mpullback_mlogDeriv]

end C1

section C2

variable [IsManifold I 2 M]

/-- The real logarithmic derivative of a smooth circle-valued map is closed. -/
theorem _root_.ContMDiffMap.mextDeriv_circleLogDeriv (u : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    mextDeriv u.circleLogDeriv.val = 0 := by
  rw [← mextDerivₗ_apply, ContMDiffMap.circleLogDeriv, SmoothForm.mextDerivₗ_mapCoeff,
    SmoothForm.mextDerivₗ_mlogDeriv, map_zero, ZeroMemClass.coe_zero]

/-- **The real logarithmic derivative of `exp (i f)` is `df`.** -/
@[simp]
theorem _root_.ContMDiffMap.circleLogDeriv_circleExp (f : C^∞⟮I, M; ℝ⟯) :
    f.circleExp.circleLogDeriv = mextDerivₗ I 0 (SmoothForm.ofFunction f) := by
  apply Subtype.ext
  ext x v
  -- `exp (i f) = exp g` with `g = L ∘ f` for the real-linear map `L t = i t`.
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := f.contMDiff.mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I 𝓘(ℝ, ℂ) (L ∘ f) x := L.mdifferentiableAt.comp x hf
  have hexp : (fun y ↦ ((f.circleExp y : Circle) : ℂ)) = fun y ↦ Complex.exp ((L ∘ f) y) := by
    funext y
    simp [L, Circle.coe_exp, mul_comm]
  have hL (t : ℝ) : (L t).im = t := by simp [L]
  rw [ContMDiffMap.circleLogDeriv_apply, hexp, mlogDeriv_exp hg, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, L.mvfderiv_comp_apply hf, hL]
  simp only [mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]

end C2

end Circle

end TauCeti
