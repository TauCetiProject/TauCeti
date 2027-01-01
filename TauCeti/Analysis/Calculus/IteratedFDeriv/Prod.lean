/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Iterated derivatives in one variable of a product

The iterated derivative of a slice `x ↦ f (p, x)` is the total iterated derivative of `f`
restricted to directions in the second factor, and likewise for a slice `p ↦ f (p, x)` in the
first factor. Consequently these partial derivatives vary continuously in both variables when `f`
is sufficiently differentiable. This gives the joint derivative continuity needed for smooth
families in function spaces. Likewise, the iterated derivatives of the slices of two maps differ at
most by their total ones (`ContDiffAt.norm_iteratedFDeriv_prod_right_sub_le`).

The same holds for the iterated derivatives of `x ↦ F (x, p.2)` in the first variable of a `C^n`
map `F` on an open subset `W` of `E × P`: they are continuous in `p` on `W`
(`ContDiffOn.continuousOn_iteratedFDeriv_partial`). The first derivative is itself `C^m` on
`W` when `F` is `C^(m+1)` (`ContDiffOn.fderiv_partial_of_isOpen`), and the `k`-th derivative is
`C^m` on `W` when `k + m ≤ n` (`ContDiffOn.contDiffOn_iteratedFDeriv_partial`). More generally,
if a family `g : Q → E → G` indexed by a bare topological space `Q` agrees locally on `Q × s` (for
a set `s` with unique derivatives) with `F (·, ξ q)` for a map `F` that is `C^n` at
`(z₀, ξ q₀)` and a continuous parameter map `ξ`, its iterated derivatives within `s` through
order `n` are jointly continuous at `(q₀, z₀)`
(`ContDiffAt.continuousAt_iteratedFDerivWithin_partial`). Joint continuity of these partial
derivatives is the hypothesis for differentiating under an integral
over a compact parameter space without differentiable structure.

The within-set versions require unique derivatives only on the product,
so they also handle coordinate domains of manifolds with boundary or corners. A slice of a
`C^n` map on `s ×ˢ t` is `C^n` on `t` (`ContDiffOn.curry_right`), with iterated
derivatives bounded by the total ones (`ContDiffOn.norm_iteratedFDerivWithin_prod_right_le`).

The norm of any joint derivative of a partial derivative is unchanged by evaluating a scalar
first derivative at one (`TauCeti.norm_iteratedFDeriv_fderiv_fst`) or currying a derivative of
a slice (`TauCeti.norm_iteratedFDeriv_fderiv_iteratedFDeriv_snd`).

For a function `g` on a normed space `E` and a normed algebra `A`, the product
`z ↦ z.2 * g z.1` on `E × A` is linear in its second variable. By the Leibniz rule, its `k`-th
iterated derivative has norm at most `‖z.2‖ ‖D^k g (z.1)‖ + k ‖D^(k-1) g (z.1)‖`
(`TauCeti.norm_iteratedFDeriv_snd_mul_comp_fst_le`). The fibrewise multiplication
`z ↦ (z.1, z.2 * g z.1)` therefore has `k`-th iterated derivative of norm at most the maximum of `1`
and this bound when `1 ≤ k` (`TauCeti.norm_iteratedFDeriv_fst_prodMk_snd_mul_comp_fst_le`). If
`‖z.2‖ ≤ Θ` and the derivatives of `g` of order at most `k` are bounded by `C ≥ 1`, this is at most
`(Θ + k) C` (`TauCeti.norm_iteratedFDeriv_fst_prodMk_snd_mul_comp_fst_le_of_le`).
-/

public section

namespace ContDiffOn

open Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞} {f : P × E → F} {s : Set P} {t : Set E}

/-- When the product has unique derivatives, differentiation in the second variable restricts
the total derivative to directions with zero first component. -/
theorem iteratedFDerivWithin_prod_right (hf : ContDiffOn 𝕜 n f (s ×ˢ t))
    (hst : UniqueDiffOn 𝕜 (s ×ˢ t)) (m : ℕ) (hm : m ≤ n)
    {p : P} (hp : p ∈ s) {x : E} (hx : x ∈ t) :
    iteratedFDerivWithin 𝕜 m (fun y ↦ f (p, y)) t x =
      (iteratedFDerivWithin 𝕜 m f (s ×ˢ t) (p, x)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr 𝕜 P E) := by
  have ht : UniqueDiffOn 𝕜 t := by
    have hsnd : Function.Surjective (ContinuousLinearMap.snd 𝕜 P E) :=
      fun y ↦ ⟨(p, y), rfl⟩
    have h := hst.image (fun _ _ ↦ hasFDerivWithinAt_snd (𝕜 := 𝕜))
      (fun _ _ ↦ hsnd.denseRange)
    simpa only [snd_image_prod ⟨p, hp⟩] using h
  let g : E →ᴬ[𝕜] P × E :=
    (ContinuousAffineMap.const 𝕜 E p).prod (ContinuousAffineMap.id 𝕜 E)
  have hpre : g ⁻¹' (s ×ˢ t) = t := by ext y; simp [g, hp]
  have hg : g.contLinear = ContinuousLinearMap.inr 𝕜 P E := by
    ext y : 1
    simpa [g] using g.contLinear_apply_vsub y 0
  have h := ((hf.of_le hm).ftaylorSeriesWithin hst).comp_continuousAffineMap g
  rw [hpre] at h
  simpa only [hg, ftaylorSeriesWithin, g, ContinuousAffineMap.prod_apply,
    ContinuousAffineMap.coe_const, ContinuousAffineMap.coe_id, Function.const_apply,
    id_eq, Function.comp_def] using
    (h.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl ht hx).symm

/-- When the product has unique derivatives, partial iterated derivatives
vary jointly continuously, including at boundary points of either set. -/
theorem continuousOn_iteratedFDerivWithin_prod_right (hf : ContDiffOn 𝕜 n f (s ×ˢ t))
    (hst : UniqueDiffOn 𝕜 (s ×ˢ t)) (m : ℕ) (hm : m ≤ n) :
    ContinuousOn (fun z : P × E ↦ iteratedFDerivWithin 𝕜 m (fun y ↦ f (z.1, y)) t z.2)
      (s ×ˢ t) := by
  refine ((ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin m ↦ ContinuousLinearMap.inr 𝕜 P E)).continuous.comp_continuousOn
      (hf.continuousOn_iteratedFDerivWithin hm hst)).congr ?_
  intro z hz
  exact hf.iteratedFDerivWithin_prod_right hst m hm hz.1 hz.2

/-- When the second variable is a scalar and the product has unique derivatives, the iterated
derivatives `(p, x) ↦ ∂ₓᵐ f (p, x)` in the second variable vary jointly continuously. -/
theorem continuousOn_iteratedDerivWithin_prod_right {f : P × 𝕜 → F} {t : Set 𝕜}
    (hf : ContDiffOn 𝕜 n f (s ×ˢ t)) (hst : UniqueDiffOn 𝕜 (s ×ˢ t)) (m : ℕ) (hm : m ≤ n) :
    ContinuousOn (fun z : P × 𝕜 ↦ iteratedDerivWithin m (fun y ↦ f (z.1, y)) t z.2) (s ×ˢ t) := by
  simpa only [iteratedDerivWithin_eq_iteratedFDerivWithin] using
    (hf.continuousOn_iteratedFDerivWithin_prod_right hst m hm).eval_const fun _ ↦ 1

/-- A slice `y ↦ f (p, y)` through a point `p ∈ s` of a `C^n` map on `s ×ˢ t` is `C^n` on `t`. -/
theorem curry_right (hf : ContDiffOn 𝕜 n f (s ×ˢ t)) {p : P} (hp : p ∈ s) :
    ContDiffOn 𝕜 n (fun y ↦ f (p, y)) t :=
  hf.comp (contDiff_prodMk_right p).contDiffOn fun _ hy ↦ ⟨hp, hy⟩

/-- When the product has unique derivatives, an iterated derivative within `t` in the second
variable is bounded by the total iterated derivative within `s ×ˢ t`, for `m ≤ n`. -/
theorem norm_iteratedFDerivWithin_prod_right_le (hf : ContDiffOn 𝕜 n f (s ×ˢ t))
    (hst : UniqueDiffOn 𝕜 (s ×ˢ t)) (m : ℕ) (hm : m ≤ n) {p : P} (hp : p ∈ s) {x : E}
    (hx : x ∈ t) :
    ‖iteratedFDerivWithin 𝕜 m (fun y ↦ f (p, y)) t x‖ ≤
      ‖iteratedFDerivWithin 𝕜 m f (s ×ˢ t) (p, x)‖ := by
  rw [hf.iteratedFDerivWithin_prod_right hst m hm hp hx]
  exact (iteratedFDerivWithin 𝕜 m f (s ×ˢ t) (p, x)).norm_compContinuous_linearIsometry_le
    fun _ ↦ LinearIsometry.inr 𝕜 P E

end ContDiffOn

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞} {f : P × E → F}

namespace ContDiffAt

variable {p : P} {x : E}

/-- If `f` is `C^n` at `(p, x)`, then for `m ≤ n` the iterated derivative in the second variable
is the total iterated derivative restricted to directions with zero first component. -/
theorem iteratedFDeriv_prod_right (hf : ContDiffAt 𝕜 n f (p, x)) (m : ℕ) (hm : m ≤ n) :
    iteratedFDeriv 𝕜 m (fun y ↦ f (p, y)) x =
      (iteratedFDeriv 𝕜 m f (p, x)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr 𝕜 P E) := by
  -- `f` is `C^m` on an open box `s ×ˢ t` around `(p, x)`, where both iterated derivatives are
  -- derivatives within the box.
  obtain ⟨u, hu, hfu⟩ := (hf.of_le hm).contDiffOn le_rfl (by simp)
  obtain ⟨s, t, hs, hp, ht, hx, hst⟩ := mem_nhds_prod_iff'.1 hu
  rw [← iteratedFDerivWithin_of_isOpen m ht hx,
    ← iteratedFDerivWithin_of_isOpen m (hs.prod ht) (Set.mk_mem_prod hp hx)]
  exact (hfu.mono hst).iteratedFDerivWithin_prod_right (hs.prod ht).uniqueDiffOn m le_rfl hp hx

/-- If `f` is `C^n` at `(p, x)`, then for `m ≤ n` the iterated derivative in the first variable
is the total iterated derivative restricted to directions with zero second component. -/
theorem iteratedFDeriv_prod_left (hf : ContDiffAt 𝕜 n f (p, x)) (m : ℕ) (hm : m ≤ n) :
    iteratedFDeriv 𝕜 m (fun q ↦ f (q, x)) p =
      (iteratedFDeriv 𝕜 m f (p, x)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl 𝕜 P E) := by
  -- After swapping the factors with `e` (so `e (x, p) = (p, x)` by definition), the slice in the
  -- first variable is a slice in the second variable.
  let e := ContinuousLinearEquiv.prodComm 𝕜 E P
  let e' : E × P →L[𝕜] P × E := e
  have h := (hf.comp (x, p) e'.contDiff.contDiffAt).iteratedFDeriv_prod_right m hm
  rw [e'.iteratedFDeriv_comp_right_of_rightInverse e.symm e.apply_symm_apply] at h
  ext v
  simpa only [e, e', ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk, ContinuousLinearMap.inr_apply] using
    DFunLike.congr_fun h v

/-- An iterated derivative in the second variable is bounded by the total iterated derivative:
`‖Dᵐ (y ↦ f (p, y)) x‖ ≤ ‖Dᵐ f (p, x)‖` when `f` is `C^n` at `(p, x)` and `m ≤ n`. -/
theorem norm_iteratedFDeriv_prod_right_le (hf : ContDiffAt 𝕜 n f (p, x)) (m : ℕ) (hm : m ≤ n) :
    ‖iteratedFDeriv 𝕜 m (fun y ↦ f (p, y)) x‖ ≤ ‖iteratedFDeriv 𝕜 m f (p, x)‖ := by
  rw [hf.iteratedFDeriv_prod_right m hm]
  exact (iteratedFDeriv 𝕜 m f (p, x)).norm_compContinuous_linearIsometry_le
    fun _ ↦ LinearIsometry.inr 𝕜 P E

/-- The iterated derivatives in the second variable of two maps `C^n` at `(p, x)` differ at most by
their total iterated derivatives: `‖Dᵐ (y ↦ f (p, y)) x - Dᵐ (y ↦ g (p, y)) x‖` is at most
`‖Dᵐ f (p, x) - Dᵐ g (p, x)‖` for `m ≤ n`. -/
theorem norm_iteratedFDeriv_prod_right_sub_le {g : P × E → F} (hf : ContDiffAt 𝕜 n f (p, x))
    (hg : ContDiffAt 𝕜 n g (p, x)) (m : ℕ) (hm : m ≤ n) :
    ‖iteratedFDeriv 𝕜 m (fun y ↦ f (p, y)) x - iteratedFDeriv 𝕜 m (fun y ↦ g (p, y)) x‖ ≤
      ‖iteratedFDeriv 𝕜 m f (p, x) - iteratedFDeriv 𝕜 m g (p, x)‖ := by
  have h : iteratedFDeriv 𝕜 m (fun y ↦ f (p, y)) x - iteratedFDeriv 𝕜 m (fun y ↦ g (p, y)) x =
      (iteratedFDeriv 𝕜 m f (p, x) - iteratedFDeriv 𝕜 m g (p, x)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr 𝕜 P E) := by
    rw [hf.iteratedFDeriv_prod_right m hm, hg.iteratedFDeriv_prod_right m hm]
    ext v
    simp
  rw [h]
  exact ContinuousMultilinearMap.norm_compContinuous_linearIsometry_le _
    fun _ ↦ LinearIsometry.inr 𝕜 P E

/-- An iterated derivative in the first variable is bounded by the total iterated derivative:
`‖Dᵐ (q ↦ f (q, x)) p‖ ≤ ‖Dᵐ f (p, x)‖` when `f` is `C^n` at `(p, x)` and `m ≤ n`. -/
theorem norm_iteratedFDeriv_prod_left_le (hf : ContDiffAt 𝕜 n f (p, x)) (m : ℕ) (hm : m ≤ n) :
    ‖iteratedFDeriv 𝕜 m (fun q ↦ f (q, x)) p‖ ≤ ‖iteratedFDeriv 𝕜 m f (p, x)‖ := by
  rw [hf.iteratedFDeriv_prod_left m hm]
  exact (iteratedFDeriv 𝕜 m f (p, x)).norm_compContinuous_linearIsometry_le
    fun _ ↦ LinearIsometry.inl 𝕜 P E

end ContDiffAt

namespace ContDiff

/-- The iterated derivatives in the second variable of a `C^n` function are jointly continuous
in the parameter and the evaluation point, through order `n`. -/
theorem continuous_iteratedFDeriv_prod_right (hf : ContDiff 𝕜 n f) (m : ℕ) (hm : m ≤ n) :
    Continuous (fun z : P × E ↦ iteratedFDeriv 𝕜 m (fun y ↦ f (z.1, y)) z.2) := by
  simp_rw [hf.contDiffAt.iteratedFDeriv_prod_right m hm]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin m ↦ ContinuousLinearMap.inr 𝕜 P E)).continuous.comp
      (hf.continuous_iteratedFDeriv hm)

end ContDiff

end

namespace TauCeti

section PartialNorms

variable {𝕜 P E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- For a scalar first variable, replacing its Fréchet derivative by the ordinary derivative
preserves the norm of every joint derivative. No differentiability assumption is needed. -/
theorem norm_iteratedFDeriv_fderiv_fst (g : 𝕜 × E → F) (p : 𝕜 × E) (m : ℕ) :
    ‖iteratedFDeriv 𝕜 m (fun z : 𝕜 × E ↦ fderiv 𝕜 (fun t ↦ g (t, z.2)) z.1) p‖ =
      ‖iteratedFDeriv 𝕜 m (fun z : 𝕜 × E ↦ deriv (fun t ↦ g (t, z.2)) z.1) p‖ := by
  let D : 𝕜 × E → 𝕜 →L[𝕜] F := fun z ↦ fderiv 𝕜 (fun t ↦ g (t, z.2)) z.1
  have h := (ContinuousLinearMap.toSpanSingletonLIE 𝕜 F).symm.norm_iteratedFDeriv_comp_left
    (𝕜 := 𝕜) D p m
  simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingletonLIE_symm_apply, deriv, D] using
    h.symm

/-- Taking the second partial derivative of the order-`j` slice gives the order-`j + 1` slice
up to currying. Every joint derivative therefore has the same norm on both sides. -/
theorem norm_iteratedFDeriv_fderiv_iteratedFDeriv_snd (f : P → E → F) (p : P × E) (m j : ℕ) :
    ‖iteratedFDeriv 𝕜 m (fun z : P × E ↦ fderiv 𝕜 (iteratedFDeriv 𝕜 j (f z.1)) z.2) p‖ =
      ‖iteratedFDeriv 𝕜 m (fun z : P × E ↦ iteratedFDeriv 𝕜 (j + 1) (f z.1) z.2) p‖ := by
  let D : P × E → E [×j + 1]→L[𝕜] F := fun z ↦ iteratedFDeriv 𝕜 (j + 1) (f z.1) z.2
  have h := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := 𝕜)
    (F := E [×j + 1]→L[𝕜] F) (G := E →L[𝕜] E [×j]→L[𝕜] F)
    (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E) F) D p m
  simpa only [fderiv_iteratedFDeriv, Function.comp_def, D] using h

end PartialNorms

section Product

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

/-- **Leibniz bound for a product linear in one variable.** For `g : E → A` of class `C^k`, the
`k`-th iterated derivative of `z ↦ z.2 * g z.1` on `E × A` has norm at most
`‖z.2‖ ‖D^k g (z.1)‖ + k ‖D^(k-1) g (z.1)‖`. -/
theorem norm_iteratedFDeriv_snd_mul_comp_fst_le {g : E → A} {k : ℕ} (hg : ContDiff 𝕜 k g)
    (z : E × A) :
    ‖iteratedFDeriv 𝕜 k (fun w : E × A ↦ w.2 * g w.1) z‖ ≤
      ‖z.2‖ * ‖iteratedFDeriv 𝕜 k g z.1‖ + k * ‖iteratedFDeriv 𝕜 (k - 1) g z.1‖ := by
  have hsnd : ContDiff 𝕜 k (Prod.snd : E × A → A) := contDiff_snd
  have hgf : ContDiff 𝕜 k (g ∘ Prod.fst : E × A → A) := hg.comp contDiff_fst
  have hle (i : ℕ) :
      ‖iteratedFDeriv 𝕜 i (g ∘ Prod.fst : E × A → A) z‖ ≤ ‖iteratedFDeriv 𝕜 i g z.1‖ :=
    z.norm_iteratedFDeriv_comp_fst.le
  refine (norm_iteratedFDeriv_mul_le hsnd hgf z le_rfl).trans ?_
  rcases k with _ | m
  · simp
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : ∑ i ∈ Finset.range m, ((m + 1).choose (i + 1 + 1) : ℝ) *
      ‖iteratedFDeriv 𝕜 (i + 1 + 1) (Prod.snd : E × A → A) z‖ *
      ‖iteratedFDeriv 𝕜 (m + 1 - (i + 1 + 1)) (g ∘ Prod.fst : E × A → A) z‖ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have h := (ContinuousLinearMap.snd 𝕜 E A).iteratedFDeriv_add_two i z
      rw [ContinuousLinearMap.coe_snd'] at h
      simp [h]
  have h1 : ‖iteratedFDeriv 𝕜 1 (Prod.snd : E × A → A) z‖ ≤ 1 :=
    norm_iteratedFDeriv_snd_le_one le_rfl z
  rw [hrest, zero_add]
  refine le_of_le_of_eq (add_le_add ?_ ?_) (add_comm _ _)
  · simp only [zero_add, Nat.choose_one_right]
    calc ((m + 1 : ℕ) : ℝ) * ‖iteratedFDeriv 𝕜 1 (Prod.snd : E × A → A) z‖ *
          ‖iteratedFDeriv 𝕜 m (g ∘ Prod.fst : E × A → A) z‖
        ≤ ((m + 1 : ℕ) : ℝ) * 1 * ‖iteratedFDeriv 𝕜 m g z.1‖ := by
          gcongr
          exact hle m
      _ = ((m + 1 : ℕ) : ℝ) * ‖iteratedFDeriv 𝕜 m g z.1‖ := by ring
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      norm_iteratedFDeriv_zero]
    gcongr
    exact hle _

/-- **Derivative bound for a fibrewise multiplication.** For `g : E → A` of class `C^k` with
`1 ≤ k`, the `k`-th iterated derivative of `z ↦ (z.1, z.2 * g z.1)` on `E × A` has norm at most
`max 1 (‖z.2‖ ‖D^k g (z.1)‖ + k ‖D^(k-1) g (z.1)‖)`. -/
theorem norm_iteratedFDeriv_fst_prodMk_snd_mul_comp_fst_le {g : E → A} {k : ℕ}
    (hg : ContDiff 𝕜 k g) (hk : 1 ≤ k) (z : E × A) :
    ‖iteratedFDeriv 𝕜 k (fun w : E × A ↦ (w.1, w.2 * g w.1)) z‖ ≤
      max 1 (‖z.2‖ * ‖iteratedFDeriv 𝕜 k g z.1‖ + k * ‖iteratedFDeriv 𝕜 (k - 1) g z.1‖) := by
  have hmul : ContDiff 𝕜 k (fun w : E × A ↦ w.2 * g w.1) :=
    contDiff_snd.mul (hg.comp contDiff_fst)
  rw [iteratedFDeriv_prodMk (f := Prod.fst) contDiff_fst.contDiffAt hmul.contDiffAt le_rfl,
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (norm_iteratedFDeriv_fst_le_one hk z)
    (norm_iteratedFDeriv_snd_mul_comp_fst_le hg z)

/-- **Derivative bound for a fibrewise multiplication by a bounded function.** For `g : E → A` of
class `C^k` with `1 ≤ k`, if `‖z.2‖ ≤ Θ` and `‖D^j g (z.1)‖ ≤ C` for all `j ≤ k`, with `1 ≤ C`,
then the `k`-th iterated derivative of `w ↦ (w.1, w.2 * g w.1)` on `E × A` has norm at most
`(Θ + k) C` at `z`. -/
theorem norm_iteratedFDeriv_fst_prodMk_snd_mul_comp_fst_le_of_le {g : E → A} {k : ℕ}
    (hg : ContDiff 𝕜 k g) (hk : 1 ≤ k) {z : E × A} {Θ C : ℝ} (hz : ‖z.2‖ ≤ Θ) (hC : 1 ≤ C)
    (hD : ∀ j, j ≤ k → ‖iteratedFDeriv 𝕜 j g z.1‖ ≤ C) :
    ‖iteratedFDeriv 𝕜 k (fun w : E × A ↦ (w.1, w.2 * g w.1)) z‖ ≤ (Θ + k) * C := by
  have hΘ : 0 ≤ Θ := (norm_nonneg _).trans hz
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine (norm_iteratedFDeriv_fst_prodMk_snd_mul_comp_fst_le hg hk z).trans (max_le ?_ ?_)
  · nlinarith
  · calc ‖z.2‖ * ‖iteratedFDeriv 𝕜 k g z.1‖ + (k : ℝ) * ‖iteratedFDeriv 𝕜 (k - 1) g z.1‖
        ≤ Θ * C + k * C := by
          gcongr
          · exact hD k le_rfl
          · exact hD (k - 1) (Nat.sub_le k 1)
      _ = (Θ + k) * C := by ring

end Product

end TauCeti

section PartialDerivatives

/-! ### Partial derivatives in the first variable on an open set -/

universe u v

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type u} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

namespace TauCeti

/-- The zeroth iterated partial derivative of `F` in `x` is continuous exactly where `F` is. -/
theorem continuousOn_iteratedFDeriv_zero_partial_iff {P G : Type*} [TopologicalSpace P]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {F : E × P → G} {W : Set (E × P)} :
    ContinuousOn (fun p : E × P ↦ iteratedFDeriv 𝕜 0 (fun x ↦ F (x, p.2)) p.1) W ↔
      ContinuousOn F W := by
  have h : (fun p : E × P ↦ iteratedFDeriv 𝕜 0 (fun x ↦ F (x, p.2)) p.1) =
      (continuousMultilinearCurryFin0 𝕜 E G).symm ∘ F := by
    ext p
    simp
  rw [h, LinearIsometryEquiv.comp_continuousOn_iff]

/-- The iterated partial derivatives of `F` in `x` stay continuous after composing with a
continuous linear map `L p.2` that depends continuously on the parameter. -/
theorem continuousOn_iteratedFDeriv_partial_clm_apply {P G G' : Type*} [TopologicalSpace P]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup G'] [NormedSpace 𝕜 G']
    {F : E × P → G} {L : P → G →L[𝕜] G'} {W : Set (E × P)} {k : ℕ}
    (hL : ContinuousOn (fun p : E × P ↦ L p.2) W)
    (hF : ∀ p ∈ W, ContDiffAt 𝕜 k (fun x ↦ F (x, p.2)) p.1)
    (h : ContinuousOn (fun p : E × P ↦ iteratedFDeriv 𝕜 k (fun x ↦ F (x, p.2)) p.1) W) :
    ContinuousOn (fun p : E × P ↦ iteratedFDeriv 𝕜 k (fun x ↦ L p.2 (F (x, p.2))) p.1) W := by
  refine (((ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 (fun _ : Fin k ↦ E) G
    G').continuous.comp_continuousOn hL).clm_apply h).congr fun p hp ↦ ?_
  exact (L p.2).iteratedFDeriv_comp_left (hF p hp) le_rfl

/-- The iterated partial derivatives of the partial derivative of `F` in `x` are continuous
wherever those of `F` of one order higher are. -/
theorem continuousOn_iteratedFDeriv_fderiv_partial {P G : Type*} [TopologicalSpace P]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {F : E × P → G} {W : Set (E × P)} {k : ℕ}
    (hF : ContinuousOn
      (fun p : E × P ↦ iteratedFDeriv 𝕜 (k + 1) (fun x ↦ F (x, p.2)) p.1) W) :
    ContinuousOn
      (fun p : E × P ↦ iteratedFDeriv 𝕜 k (fderiv 𝕜 fun x ↦ F (x, p.2)) p.1) W := by
  refine ((continuousMultilinearCurryRightEquiv' 𝕜 k E G).continuous.comp_continuousOn hF).congr
    fun p _ ↦ ?_
  simp [iteratedFDeriv_succ_eq_comp_right]

end TauCeti

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] {W : Set (E × P)}

/-- **Partial derivatives in the first variable.** If `F` is `C^(m+1)` on an open set
`W ⊆ E × P`, then the derivative of `x ↦ F (x, p.2)` at `p.1` is `C^m` in `p` on `W`. -/
theorem ContDiffOn.fderiv_partial_of_isOpen {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {F : E × P → G} {m : WithTop ℕ∞} (hF : ContDiffOn 𝕜 (m + 1) F W)
    (hW : IsOpen W) :
    ContDiffOn 𝕜 m (fun p : E × P ↦ fderiv 𝕜 (fun x ↦ F (x, p.2)) p.1) W := by
  intro p hp
  have hFp : ContDiffAt 𝕜 (m + 1) (fun q : (E × P) × E ↦ F (q.2, q.1.2)) (p, p.1) :=
    (hF.contDiffAt (hW.mem_nhds hp)).comp (p, p.1) (by fun_prop)
  exact (ContDiffAt.fderiv (f := fun (q : E × P) (x : E) ↦ F (x, q.2)) hFp contDiffAt_fst
    le_rfl).contDiffWithinAt

/-- **Smoothness of iterated partial derivatives.** If `F` is `C^n` on an open set
`W ⊆ E × P` and `k + m ≤ n`, then the `k`-th derivative of `x ↦ F (x, p.2)` at `p.1` is `C^m` in
`p` on `W`. -/
theorem ContDiffOn.contDiffOn_iteratedFDeriv_partial {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {F : E × P → G} {n m : WithTop ℕ∞} (hF : ContDiffOn 𝕜 n F W)
    (hW : IsOpen W) {k : ℕ} (hkm : k + m ≤ n) :
    ContDiffOn 𝕜 m (fun p : E × P ↦ iteratedFDeriv 𝕜 k (fun x ↦ F (x, p.2)) p.1) W := by
  induction k generalizing m with
  | zero =>
    have h : (fun p : E × P ↦ iteratedFDeriv 𝕜 0 (fun x ↦ F (x, p.2)) p.1) =
        (continuousMultilinearCurryFin0 𝕜 E G).symm ∘ F := by
      ext p
      simp
    rw [h]
    exact (continuousMultilinearCurryFin0 𝕜 E G).symm.contDiff.comp_contDiffOn
      (hF.of_le (by simpa using hkm))
  | succ k ih =>
    -- The `(k+1)`-th derivative uncurries the derivative of the `k`-th one.
    have hD := ContDiffOn.fderiv_partial_of_isOpen
      (ih (m := m + 1) (by push_cast at hkm; rwa [add_comm m, ← add_assoc])) hW
    refine ((continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (k + 1) ↦ E) G).symm.contDiff
      |>.comp_contDiffOn hD).congr fun p _ ↦ ?_
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, Function.comp_apply]

/-- **Continuity of iterated partial derivatives.** If `F` is `C^n` on an open set `W ⊆ E × P`,
then for every `k ≤ n` the `k`-th derivative of `x ↦ F (x, p.2)` at `p.1` is continuous in `p`
on `W`. -/
theorem ContDiffOn.continuousOn_iteratedFDeriv_partial {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {F : E × P → G} {n : WithTop ℕ∞} (hF : ContDiffOn 𝕜 n F W) (hW : IsOpen W)
    {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ n) :
    ContinuousOn (fun p : E × P ↦ iteratedFDeriv 𝕜 k (fun x ↦ F (x, p.2)) p.1) W :=
  (hF.contDiffOn_iteratedFDeriv_partial hW (m := 0) (by simpa using hk)).continuousOn

open scoped Topology in
/-- If a family `g : Q → E → G` indexed by a topological space `Q` agrees near `(q₀, z₀)` on
`Q × s` with `F (·, ξ q)` for a map `F : E × P → G` that is `C^n` at `(z₀, ξ q₀)` and a parameter
map `ξ : Q → P` continuous at `q₀`, and `s` has unique derivatives, then for every `m ≤ n` its
`m`-th iterated derivative within `s` is jointly continuous at `(q₀, z₀)`. -/
theorem ContDiffAt.continuousAt_iteratedFDerivWithin_partial {Q : Type*} [TopologicalSpace Q]
    {G : Type v} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {g : Q → E → G} {s : Set E}
    {q₀ : Q} {z₀ : s} {F : E × P → G} {ξ : Q → P} {n : WithTop ℕ∞}
    (hF : ContDiffAt 𝕜 n F ((z₀ : E), ξ q₀)) (hs : UniqueDiffOn 𝕜 s) (hξ : ContinuousAt ξ q₀)
    (hagree : ∀ᶠ q : Q × s in 𝓝 (q₀, z₀), g q.1 q.2 = F (q.2, ξ q.1))
    (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ n) :
    ContinuousAt (fun q : Q × s ↦ iteratedFDerivWithin 𝕜 m (g q.1) s q.2) (q₀, z₀) := by
  obtain ⟨W, hWo, h₀W, hFW'⟩ := (hF.of_le hm).contDiffOn' le_rfl (by simp)
  have hFW : ContDiffOn 𝕜 m F W := by simpa using hFW'
  have hpart_cont : ContinuousAt
      (fun w : E × P ↦ iteratedFDeriv 𝕜 m (fun b ↦ F (b, w.2)) w.1) ((z₀ : E), ξ q₀) :=
    (hFW.continuousOn_iteratedFDeriv_partial hWo le_rfl).continuousAt (hWo.mem_nhds h₀W)
  let Θ : Q × s → E × P := fun q ↦ (q.2, ξ q.1)
  have hΘ_cont : ContinuousAt Θ (q₀, z₀) :=
    (continuous_subtypeVal.comp continuous_snd).continuousAt.prodMk
      (hξ.comp continuous_fst.continuousAt)
  obtain ⟨Uq, Uz, hUqo, hq₀Uq, hUzo, hz₀Uz, hUqUz⟩ := mem_nhds_prod_iff'.1
    (hagree.and (hΘ_cont.preimage_mem_nhds (hWo.mem_nhds h₀W)))
  obtain ⟨Uz', hUz'o, hUz'_eq⟩ := isOpen_induced_iff.1 hUzo
  refine (hpart_cont.comp_of_eq hΘ_cont rfl).congr ?_
  filter_upwards [(hUqo.prod hUzo).mem_nhds ⟨hq₀Uq, hz₀Uz⟩] with ⟨q, z⟩ ⟨hq, hz⟩
  have hzUz' : (z : E) ∈ Uz' := by rwa [← hUz'_eq] at hz
  have hW_qz : ((z : E), ξ q) ∈ W := (hUqUz ⟨hq, hz⟩).2
  have hslice : ContDiffAt 𝕜 m (fun b ↦ F (b, ξ q)) (z : E) :=
    (hFW.contDiffAt (hWo.mem_nhds hW_qz)).comp (z : E) (contDiffAt_id.prodMk contDiffAt_const)
  have heq : Set.EqOn (g q) (fun b ↦ F (b, ξ q)) (s ∩ Uz') := fun b hb ↦ by
    have hbUz : (⟨b, hb.1⟩ : s) ∈ Uz := by rw [← hUz'_eq]; exact hb.2
    exact (hUqUz (Set.mk_mem_prod hq hbUz)).1
  symm
  rw [← iteratedFDerivWithin_inter_open hUz'o hzUz',
    iteratedFDerivWithin_congr heq ⟨z.property, hzUz'⟩,
    iteratedFDerivWithin_inter_open hUz'o hzUz']
  exact iteratedFDerivWithin_eq_iteratedFDeriv hs hslice z.property

end PartialDerivatives
