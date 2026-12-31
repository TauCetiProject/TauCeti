/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import TauCeti.NumericalAnalysis.QuasiMonteCarlo.WeightedKernel
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.InnerProductSpace.Reproducing
import TauCeti.Analysis.InnerProductSpace.Reproducing.Feature
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PrimitiveUnique

/-!
# The weighted spaces in one variable

The anchored and the unanchored kernel with one variable and weight `γ > 0` have the same
functions: the `h` on `[0, 1]` with `h(x) = h(c) + ∫_c^x g` for some `g` in `L²[0, 1]`, that is the
absolutely continuous functions with a square integrable derivative `g`. The squared norms are

* `f(c)² + γ⁻¹ ∫₀¹ g²` for the anchored kernel with anchor `c`,
* `(∫₀¹ f)² + γ⁻¹ ∫₀¹ g²` for the unanchored kernel.

The results hold for every reproducing kernel Hilbert space with the given kernel. The proof uses
the feature space `ℝ × L²[0, 1]`: the kernel is `1 + γ ⟪p x, p y⟫` for a family `p x` in
`L²[0, 1]` such that `⟪p x, u⟫ - ⟪p c, u⟫ = ∫_c^x u`. In the anchored case `p x` is the indicator
of the interval between `c` and `x`, with the sign of `x - c`; in the unanchored case it is the
indicator of `(0, x]` minus the function `t ↦ 1 - t`.

## Main definitions

* `TauCeti.cubeOnePoint c hc`: the point `c` of `[0, 1]` as a point of the cube `Cube 1`.

## Main results

* `TauCeti.anchored_one_range_and_norm`, `TauCeti.unanchored_one_range_and_norm`: the functions and
  the norm of the two spaces.
* `TauCeti.inner_eq_of_kernel_eq_anchoredKernel_one`,
  `TauCeti.inner_eq_of_kernel_eq_unanchoredKernel_one`: the inner products.

## References

* J. Dick, F. Y. Kuo, I. H. Sloan, *High-dimensional integration: the quasi-Monte Carlo way*,
  Acta Numerica 22 (2013), 133–288: p. 179 (anchored) and §4.3, p. 182 (unanchored).
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace TauCeti

/-! ### Points of the cube in one variable -/

/-- The point `c` of the unit interval as a point of the one-dimensional unit cube. -/
def cubeOnePoint (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) : Cube 1 := fun _ ↦ ⟨c, hc⟩

/-- The defining formula of `cubeOnePoint`. -/
theorem cubeOnePoint_def (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    cubeOnePoint c hc = fun _ ↦ ⟨c, hc⟩ := (rfl)

/-- The coordinate of `cubeOnePoint c hc` is `c`. -/
@[simp]
theorem coe_cubeOnePoint_apply (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (j : Fin 1) :
    (cubeOnePoint c hc j : ℝ) = c := by
  rw [cubeOnePoint_def]

/-- Every point of the one-dimensional cube is `cubeOnePoint` of its coordinate. -/
@[simp]
theorem cubeOnePoint_coe_apply_zero (x : Cube 1) : cubeOnePoint (x 0) (x 0).property = x := by
  ext j
  rw [coe_cubeOnePoint_apply, Subsingleton.elim j 0]

/-! ### Representers of the primitive in `L²[0, 1]` -/

/-- The space `L²[0, 1]`. -/
private abbrev L2Unit : Type := Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))

/-- The element of `L²[0, 1]` that represents `u ↦ ∫_c^x u`: the indicator of the interval between
`c` and `x`, with the sign of `x - c`. -/
private noncomputable def primitiveVector (c x : ℝ) : L2Unit :=
  (if c ≤ x then 1 else -1 : ℝ) •
    indicatorConstLp 2 (measurableSet_uIoc (a := c) (b := x)) (measure_ne_top _ _) (1 : ℝ)

variable {c x y : ℝ}

/-- The interval between two points of `[0, 1]` is contained in `[0, 1]`. -/
private theorem uIoc_subset_unit (hc : c ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    uIoc c x ⊆ Icc 0 1 :=
  uIoc_subset_uIcc.trans (uIcc_subset_Icc hc hx)

/-- The inner product with `primitiveVector c x` is the integral from `c` to `x`. -/
private theorem inner_primitiveVector (hc : c ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (u : L2Unit) : ⟪primitiveVector c x, u⟫ = ∫ t in c..x, u t := by
  rw [primitiveVector, real_inner_smul_left, L2.inner_indicatorConstLp_one,
    Measure.restrict_restrict_of_subset (uIoc_subset_unit hc hx),
    intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_eq_mul]

/-- The Gram kernel of the representers is the anchored kernel in one variable. -/
private theorem inner_primitiveVector_primitiveVector (hc : c ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ⟪primitiveVector c x, primitiveVector c y⟫ = anchoredEta c x y := by
  rw [primitiveVector, primitiveVector, real_inner_smul_left, real_inner_smul_right,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
    measureReal_restrict_apply (measurableSet_uIoc.inter measurableSet_uIoc),
    inter_eq_self_of_subset_left (inter_subset_left.trans (uIoc_subset_unit hc hx)),
    ← anchoredEta_eq_volume_real, anchoredEta_def]
  grind

/-- The function `t ↦ 1 - t` is square integrable on `[0, 1]`. -/
private theorem memLp_one_sub :
    MemLp (fun t : ℝ ↦ 1 - t) 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  refine MemLp.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [ht.1, ht.2]

/-- The element of `L²[0, 1]` that represents `u ↦ ∫₀^x u - ∫₀¹ (1 - t) u(t) dt`, the value at `x`
of the primitive of `u` with mean zero. -/
private noncomputable def meanZeroVector (x : ℝ) : L2Unit :=
  primitiveVector 0 x - memLp_one_sub.toLp _

/-- The Gram kernel of the representers `meanZeroVector` is the unanchored kernel in one
variable. -/
private theorem inner_meanZeroVector (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ⟪meanZeroVector x, meanZeroVector y⟫ = unanchoredEta x y := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hm : memLp_one_sub.toLp _ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ 1 - t :=
    memLp_one_sub.coeFn_toLp
  have h1 {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
      ⟪primitiveVector 0 z, memLp_one_sub.toLp _⟫ = z - z ^ 2 / 2 := by
    rw [inner_primitiveVector h0 hz, intervalIntegral.integral_congr_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset (uIoc_subset_unit h0 hz) hm),
      intervalIntegral.integral_sub (by simp) (by simp)]
    simp
  have h2 : ⟪memLp_one_sub.toLp (fun t : ℝ ↦ 1 - t), memLp_one_sub.toLp _⟫ = 1 / 3 := by
    rw [L2.inner_def, integral_congr_ae (g := fun t ↦ (1 - t) ^ 2) (by
      filter_upwards [hm] with t ht
      simp [ht, sq]), integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun t ↦ t ^ 2),
      integral_pow]
    norm_num
  rw [meanZeroVector, meanZeroVector, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_primitiveVector_primitiveVector h0 hx, h1 hx, real_inner_comm, h1 hy, h2,
    anchoredEta_def]
  rcases le_total x y with hxy | hxy
  · rw [unanchoredEta_of_le hxy]
    grind
  · rw [unanchoredEta_comm, unanchoredEta_of_le hxy]
    grind

/-! ### The space of a kernel `1 + γ ⟪p x, p y⟫` -/

section Model

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [RKHS ℝ H (Cube 1) ℝ] {γ : ℝ} {b : Cube 1}

/-- If the kernel of `H` is `1 + γ ⟪p x, p y⟫` and `⟪p x, u⟫ - ⟪p b, u⟫ = ∫_b^x u`, then `H` is
isometric to `ℝ × L²[0, 1]`, where the function of `(a, u)` is `x ↦ a + √γ ⟪p x, u⟫`. -/
private theorem exists_equiv [CompleteSpace H] {p : Cube 1 → L2Unit} (hγ : 0 < γ)
    (hK : ∀ x y, RKHS.kernel H x y 1 = 1 + γ * ⟪p x, p y⟫)
    (hp : ∀ (x : Cube 1) (u : L2Unit), ⟪p x, u⟫ = ⟪p b, u⟫ + ∫ t in (b 0 : ℝ)..(x 0 : ℝ), u t) :
    ∃ e : H ≃ₗᵢ[ℝ] WithLp 2 (ℝ × L2Unit), ∀ (f : H) (x : Cube 1),
      f x = (e f).fst + √γ * ⟪p x, (e f).snd⟫ := by
  have hs : √γ ≠ 0 := (Real.sqrt_pos.2 hγ).ne'
  have hφ (x : Cube 1) (v : WithLp 2 (ℝ × L2Unit)) :
      ⟪WithLp.toLp 2 ((1 : ℝ), √γ • p x), v⟫ = v.fst + √γ * ⟪p x, v.snd⟫ := by
    simp [WithLp.prod_inner_apply, real_inner_smul_left]
  obtain ⟨e, he⟩ := RKHS.exists_linearIsometryEquiv_apply_eq_inner (H := H)
    (φ := fun x ↦ WithLp.toLp 2 ((1 : ℝ), √γ • p x)) (fun x y ↦ by
      rw [hK, hφ, WithLp.toLp_fst, WithLp.toLp_snd, real_inner_smul_right, ← mul_assoc,
        Real.mul_self_sqrt hγ.le]) fun v hv ↦ by
    simp only [hφ] at hv
    -- The primitive of `v.snd` from `b` vanishes, so `v.snd = 0`.
    have hsnd : v.snd = 0 := by
      refine Lp.ext (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
      refine intervalIntegral.ae_eq_of_forall_integral_eq (b 0).property
        ((Lp.memLp v.snd).integrable one_le_two) (integrable_zero _ _ _) fun t ht ↦ ?_
      have h1 := hv (cubeOnePoint t ht)
      rw [hp, coe_cubeOnePoint_apply, mul_add, ← add_assoc, hv b, zero_add] at h1
      simpa using (mul_eq_zero.1 h1).resolve_left hs
    have hfst : v.fst = 0 := by simpa [hsnd] using hv b
    exact WithLp.ofLp_injective 2 (Prod.ext hfst hsnd)
  exact ⟨e, fun f x ↦ by rw [he, hφ]⟩

/-- The functions of the space are the primitives of square integrable functions. -/
private theorem mem_range_iff {p : Cube 1 → L2Unit} {e : H ≃ₗᵢ[ℝ] WithLp 2 (ℝ × L2Unit)}
    (hγ : 0 < γ)
    (hp : ∀ (x : Cube 1) (u : L2Unit), ⟪p x, u⟫ = ⟪p b, u⟫ + ∫ t in (b 0 : ℝ)..(x 0 : ℝ), u t)
    (he : ∀ (f : H) (x : Cube 1), f x = (e f).fst + √γ * ⟪p x, (e f).snd⟫) (h : Cube 1 → ℝ) :
    h ∈ range (fun f : H ↦ (f : Cube 1 → ℝ)) ↔
      ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
        ∀ x : Cube 1, h x = h b + ∫ t in (b 0 : ℝ)..(x 0 : ℝ), g t := by
  have hs : √γ ≠ 0 := (Real.sqrt_pos.2 hγ).ne'
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun t ↦ √γ * (e f).snd t, (Lp.memLp _).const_mul _, fun x ↦ ?_⟩
    dsimp only
    rw [he f x, he f b, hp x, intervalIntegral.integral_const_mul]
    ring
  · rintro ⟨g, hg, hgh⟩
    refine ⟨e.symm (WithLp.toLp 2 (h b - ⟪p b, hg.toLp g⟫, (√γ)⁻¹ • hg.toLp g)),
      funext fun x ↦ ?_⟩
    have hint : ∫ t in (b 0 : ℝ)..(x 0 : ℝ), hg.toLp g t = ∫ t in (b 0 : ℝ)..(x 0 : ℝ), g t :=
      intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae_restrict_of_subset
        (uIoc_subset_unit (b 0).property (x 0).property) hg.coeFn_toLp)
    dsimp only
    rw [he, LinearIsometryEquiv.apply_symm_apply, hgh x, ← hint, WithLp.toLp_fst, WithLp.toLp_snd,
      real_inner_smul_right, mul_inv_cancel_left₀ hs, hp x]
    ring

/-- The inner product of two functions of the space, in terms of their derivatives and of the
first components of the model. -/
private theorem inner_eq_fst_mul_fst_add {p : Cube 1 → L2Unit}
    {e : H ≃ₗᵢ[ℝ] WithLp 2 (ℝ × L2Unit)} (hγ : 0 < γ)
    (hp : ∀ (x : Cube 1) (u : L2Unit), ⟪p x, u⟫ = ⟪p b, u⟫ + ∫ t in (b 0 : ℝ)..(x 0 : ℝ), u t)
    (he : ∀ (f : H) (x : Cube 1), f x = (e f).fst + √γ * ⟪p x, (e f).snd⟫) {f₁ f₂ : H}
    {g₁ g₂ : ℝ → ℝ} (hg₁ : MemLp g₁ 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (hg₂ : MemLp g₂ 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (h₁ : ∀ x : Cube 1, f₁ x = f₁ b + ∫ t in (b 0 : ℝ)..(x 0 : ℝ), g₁ t)
    (h₂ : ∀ x : Cube 1, f₂ x = f₂ b + ∫ t in (b 0 : ℝ)..(x 0 : ℝ), g₂ t) :
    ⟪f₁, f₂⟫ = (e f₁).fst * (e f₂).fst + γ⁻¹ * ∫ t in Icc (0 : ℝ) 1, g₁ t * g₂ t := by
  -- The derivative of `f` is `√γ` times the second component of `e f`.
  have hae {f : H} {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1)))
      (h : ∀ x : Cube 1, f x = f b + ∫ t in (b 0 : ℝ)..(x 0 : ℝ), g t) :
      g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ √γ * (e f).snd t := by
    refine intervalIntegral.ae_eq_of_forall_integral_eq (b 0).property
      (hg.integrable one_le_two) (((Lp.memLp _).const_mul _).integrable one_le_two) fun t ht ↦ ?_
    have h1 := h (cubeOnePoint t ht)
    rw [he f, he f b, hp, coe_cubeOnePoint_apply] at h1
    rw [intervalIntegral.integral_const_mul]
    linarith
  have hint : ∫ t in Icc (0 : ℝ) 1, g₁ t * g₂ t = γ * ⟪(e f₁).snd, (e f₂).snd⟫ := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae hg₁ h₁, hae hg₂ h₂] with t h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_mul_mul_comm, Real.mul_self_sqrt hγ.le,
      mul_comm ((e f₁).snd t)]
  rw [hint, inv_mul_cancel_left₀ hγ.ne', ← e.inner_map_map, WithLp.prod_inner_apply]
  simp [mul_comm]

end Model

/-! ### The anchored space -/

section Anchored

variable {γ : ℕ → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Cube 1) ℝ]

/-- The model of the anchored space, in which the first component is the value at the anchor. -/
private theorem exists_equiv_anchored (hγ : 0 < γ 0) (hc : c ∈ Icc (0 : ℝ) 1)
    (hK : RKHS.kernel H = positiveDefiniteKernelOperator (anchoredKernel 1 γ c)) :
    ∃ e : H ≃ₗᵢ[ℝ] WithLp 2 (ℝ × L2Unit), (∀ (f : H) (x : Cube 1),
      f x = (e f).fst + √(γ 0) * ⟪primitiveVector c (x 0), (e f).snd⟫) ∧
        ∀ f : H, (e f).fst = f (cubeOnePoint c hc) := by
  obtain ⟨e, he⟩ := exists_equiv (H := H) (p := fun x ↦ primitiveVector c (x 0))
    (b := cubeOnePoint c hc) hγ (fun x y ↦ by
      rw [hK, positiveDefiniteKernelOperator_apply, mul_one, anchoredKernel_def,
        inner_primitiveVector_primitiveVector hc (x 0).property]
      simp) fun x u ↦ by
        simp [inner_primitiveVector hc (x 0).property, inner_primitiveVector hc hc]
  exact ⟨e, he, fun f ↦ by simp [he f, inner_primitiveVector hc hc]⟩

/-- **The inner product of the anchored space in one variable.** Let `H` be the reproducing kernel
Hilbert space of the anchored kernel with anchor `c` and weight `γ > 0`. If `f₁` and `f₂` in `H` are
the primitives of `g₁` and `g₂` in `L²[0, 1]`, then
`⟪f₁, f₂⟫ = f₁(c) f₂(c) + γ⁻¹ ∫₀¹ g₁ g₂`. -/
theorem inner_eq_of_kernel_eq_anchoredKernel_one (hγ : 0 < γ 0) (hc : c ∈ Icc (0 : ℝ) 1)
    (hK : RKHS.kernel H = positiveDefiniteKernelOperator (anchoredKernel 1 γ c)) {f₁ f₂ : H}
    {g₁ g₂ : ℝ → ℝ} (hg₁ : MemLp g₁ 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (hg₂ : MemLp g₂ 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (h₁ : ∀ x : Cube 1, f₁ x = f₁ (cubeOnePoint c hc) + ∫ t in c..(x 0 : ℝ), g₁ t)
    (h₂ : ∀ x : Cube 1, f₂ x = f₂ (cubeOnePoint c hc) + ∫ t in c..(x 0 : ℝ), g₂ t) :
    ⟪f₁, f₂⟫ = f₁ (cubeOnePoint c hc) * f₂ (cubeOnePoint c hc) +
      (γ 0)⁻¹ * ∫ t in Icc (0 : ℝ) 1, g₁ t * g₂ t := by
  obtain ⟨e, he, hfst⟩ := exists_equiv_anchored hγ hc hK
  rw [← hfst, ← hfst]
  refine inner_eq_fst_mul_fst_add (b := cubeOnePoint c hc) hγ (fun x u ↦ ?_) he hg₁ hg₂ ?_ ?_
  · simp [inner_primitiveVector hc (x 0).property, inner_primitiveVector hc hc]
  · simpa using h₁
  · simpa using h₂

/-- **The anchored space in one variable.** Let `H` be the reproducing kernel Hilbert space of the
anchored kernel with anchor `c` in `[0, 1]` and weight `γ > 0`. The functions of `H` are exactly the
`h` with `h(x) = h(c) + ∫_c^x g` for some `g` in `L²[0, 1]`, and
`‖f‖² = f(c)² + γ⁻¹ ∫₀¹ g²`. -/
theorem anchored_one_range_and_norm (hγ : 0 < γ 0) (hc : c ∈ Icc (0 : ℝ) 1) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube 1) ℝ]
    (hK : RKHS.kernel H = positiveDefiniteKernelOperator (anchoredKernel 1 γ c)) :
    (∀ h : Cube 1 → ℝ, h ∈ range (fun f : H ↦ (f : Cube 1 → ℝ)) ↔
      ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
        ∀ x : Cube 1, h x = h (cubeOnePoint c hc) + ∫ t in c..(x 0 : ℝ), g t) ∧
    ∀ (f : H) (g : ℝ → ℝ), MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1)) →
      (∀ x : Cube 1, f x = f (cubeOnePoint c hc) + ∫ t in c..(x 0 : ℝ), g t) →
      ‖f‖ ^ 2 = f (cubeOnePoint c hc) ^ 2 + (γ 0)⁻¹ * ∫ t in Icc (0 : ℝ) 1, g t ^ 2 := by
  refine ⟨fun h ↦ ?_, fun f g hg hf ↦ ?_⟩
  · obtain ⟨e, he, -⟩ := exists_equiv_anchored hγ hc hK
    simpa using mem_range_iff (b := cubeOnePoint c hc) hγ (fun x u ↦ by
      simp [inner_primitiveVector hc (x 0).property, inner_primitiveVector hc hc]) he h
  · rw [← real_inner_self_eq_norm_sq,
      inner_eq_of_kernel_eq_anchoredKernel_one hγ hc hK hg hg hf hf]
    simp only [sq]

end Anchored

/-! ### The unanchored space -/

section Unanchored

variable {γ : ℕ → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Cube 1) ℝ]

/-- The vectors `meanZeroVector x` represent the primitives from `0`, up to a constant. -/
private theorem inner_meanZeroVector_eq (h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (x : Cube 1) (u : L2Unit) :
    ⟪meanZeroVector (x 0), u⟫ = ⟪meanZeroVector (cubeOnePoint 0 h0 0), u⟫ +
      ∫ t in (cubeOnePoint 0 h0 0 : ℝ)..(x 0 : ℝ), u t := by
  simp only [coe_cubeOnePoint_apply, meanZeroVector, inner_sub_left,
    inner_primitiveVector h0 (x 0).property, inner_primitiveVector h0 h0,
    intervalIntegral.integral_same]
  ring

/-- The model of the unanchored space, in which the first component is the integral. -/
private theorem exists_equiv_unanchored (hγ : 0 < γ 0)
    (hK : RKHS.kernel H =
      positiveDefiniteKernelOperator (unanchoredKernel 1 (productWeights γ 1))) :
    ∃ e : H ≃ₗᵢ[ℝ] WithLp 2 (ℝ × L2Unit), (∀ (f : H) (x : Cube 1),
      f x = (e f).fst + √(γ 0) * ⟪meanZeroVector (x 0), (e f).snd⟫) ∧
        ∀ f : H, (e f).fst = ∫ x, f x := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hK' (x y : Cube 1) :
      RKHS.kernel H x y 1 = unanchoredKernel 1 (productWeights γ 1) x y := by
    rw [hK, positiveDefiniteKernelOperator_apply, mul_one]
  obtain ⟨e, he⟩ := exists_equiv (H := H) (p := fun x ↦ meanZeroVector (x 0))
    (b := cubeOnePoint 0 h0) hγ (fun x y ↦ by
      rw [hK', unanchoredKernel_productWeights,
        inner_meanZeroVector (x 0).property (y 0).property]
      simp) (inner_meanZeroVector_eq h0)
  refine ⟨e, he, fun f ↦ ?_⟩
  -- The integral is the inner product with `∫ K(·, y) dy = 1`, the function of `(1, 0)`.
  have hint : Integrable (fun x ↦ RKHS.kerFun H x 1) (volume : Measure (Cube 1)) :=
    RKHS.integrable_kerFun_of_compactSpace (by
      simp only [hK']
      exact continuous_unanchoredKernel 1 _)
  have hone : ∫ x : Cube 1, RKHS.kerFun H x 1 = e.symm (WithLp.toLp 2 (1, 0)) := by
    ext y
    rw [RKHS.integral_kerFun_apply hint, he]
    simp [hK']
  rw [← RKHS.inner_integral_kerFun hint, hone, ← e.inner_map_map,
    LinearIsometryEquiv.apply_symm_apply, WithLp.prod_inner_apply]
  simp

/-- **The inner product of the unanchored space in one variable.** Let `H` be the reproducing kernel
Hilbert space of the unanchored kernel with weight `γ > 0`. If `f₁` and `f₂` in `H` are the
primitives of `g₁` and `g₂` in `L²[0, 1]`, then
`⟪f₁, f₂⟫ = (∫₀¹ f₁) (∫₀¹ f₂) + γ⁻¹ ∫₀¹ g₁ g₂`. -/
theorem inner_eq_of_kernel_eq_unanchoredKernel_one (hγ : 0 < γ 0)
    (hK : RKHS.kernel H =
      positiveDefiniteKernelOperator (unanchoredKernel 1 (productWeights γ 1))) {f₁ f₂ : H}
    {g₁ g₂ : ℝ → ℝ} (hg₁ : MemLp g₁ 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (hg₂ : MemLp g₂ 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (h₁ : ∀ x : Cube 1, f₁ x = f₁ (cubeOnePoint 0 (by simp)) + ∫ t in 0..(x 0 : ℝ), g₁ t)
    (h₂ : ∀ x : Cube 1, f₂ x = f₂ (cubeOnePoint 0 (by simp)) + ∫ t in 0..(x 0 : ℝ), g₂ t) :
    ⟪f₁, f₂⟫ = (∫ x, f₁ x) * (∫ x, f₂ x) +
      (γ 0)⁻¹ * ∫ t in Icc (0 : ℝ) 1, g₁ t * g₂ t := by
  obtain ⟨e, he, hfst⟩ := exists_equiv_unanchored hγ hK
  rw [← hfst, ← hfst]
  exact inner_eq_fst_mul_fst_add hγ (inner_meanZeroVector_eq (by simp)) he hg₁ hg₂
    (by simpa using h₁) (by simpa using h₂)

/-- **The unanchored space in one variable.** Let `H` be the reproducing kernel Hilbert space of the
unanchored kernel with weight `γ > 0`. The functions of `H` are exactly the `h` with
`h(x) = h(0) + ∫₀^x g` for some `g` in `L²[0, 1]`, and `‖f‖² = (∫₀¹ f)² + γ⁻¹ ∫₀¹ g²`. -/
theorem unanchored_one_range_and_norm (hγ : 0 < γ 0) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube 1) ℝ]
    (hK : RKHS.kernel H =
      positiveDefiniteKernelOperator (unanchoredKernel 1 (productWeights γ 1))) :
    (∀ h : Cube 1 → ℝ, h ∈ range (fun f : H ↦ (f : Cube 1 → ℝ)) ↔
      ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
        ∀ x : Cube 1, h x = h (cubeOnePoint 0 (by simp)) + ∫ t in 0..(x 0 : ℝ), g t) ∧
    ∀ (f : H) (g : ℝ → ℝ), MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1)) →
      (∀ x : Cube 1, f x = f (cubeOnePoint 0 (by simp)) + ∫ t in 0..(x 0 : ℝ), g t) →
      ‖f‖ ^ 2 = (∫ x, f x) ^ 2 + (γ 0)⁻¹ * ∫ t in Icc (0 : ℝ) 1, g t ^ 2 := by
  refine ⟨fun h ↦ ?_, fun f g hg hf ↦ ?_⟩
  · obtain ⟨e, he, -⟩ := exists_equiv_unanchored hγ hK
    simpa using mem_range_iff hγ (inner_meanZeroVector_eq (by simp)) he h
  · rw [← real_inner_self_eq_norm_sq,
      inner_eq_of_kernel_eq_unanchoredKernel_one hγ hK hg hg hf hf]
    simp only [sq]

end Unanchored

end TauCeti
