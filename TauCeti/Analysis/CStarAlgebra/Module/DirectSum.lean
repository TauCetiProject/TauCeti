/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import TauCeti.Analysis.CStarAlgebra.Module.FiniteFamily
import TauCeti.Analysis.CStarAlgebra.Module.Action

/-!
# Hilbert direct sums of Hilbert C⋆-modules

For a family `E i` of Hilbert C⋆-modules over a C⋆-algebra `A`, indexed by an arbitrary type, the
*Hilbert direct sum* `TauCeti.HilbertDirectSum A E` consists of the families `x` with `x i : E i`
for which the series `∑ i, ⟪x i, x i⟫_A` converges unconditionally in the norm of `A`, that is,
for which the net of its finite partial sums converges. Its inner product is
`⟪x, y⟫_A = ∑' i, ⟪x i, y i⟫_A`, and it is again a Hilbert C⋆-module over `A`, complete when every
`E i` is.

The condition is convergence of a series in `A`, not of the scalar series `∑ i, ‖x i‖ ^ 2`:
over a general C⋆-algebra it is implied by, and not equivalent to, the convergence of the latter,
and it is not implied by boundedness of the partial sums. All norm estimates therefore go through
the finite partial sums `∑ i ∈ s, ⟪x i, x i⟫_A`, which the Cauchy–Schwarz and triangle
inequalities for finite families control.

Finite orthogonal sums are Mathlib's `C⋆ᵐᵒᵈ(A, Π i, E i)`; this file is about arbitrary index
types. Right Hilbert `B`-modules are the case `A = Bᵐᵒᵖ`, as everywhere for Mathlib's
`CStarModule`. The Hilbert direct sum of countably many copies of a C⋆-algebra, as a module over
itself, is the standard Hilbert module of Kasparov's stabilization theorem.

## Main declarations

* `TauCeti.HilbertDirectSum`: the Hilbert direct sum of a family of Hilbert C⋆-modules.
* `TauCeti.HilbertDirectSum.summable_inner`, `TauCeti.HilbertDirectSum.hasSum_inner`,
  `TauCeti.HilbertDirectSum.inner_def`: the series `∑ i, ⟪x i, y i⟫_A` converges, and its sum is
  the inner product.
* `TauCeti.HilbertDirectSum.instCStarModule`, `TauCeti.HilbertDirectSum.instCompleteSpace`: the
  Hilbert direct sum is a Hilbert C⋆-module, complete when its summands are.
* `TauCeti.HilbertDirectSum.norm_sum_inner_self_le`,
  `TauCeti.HilbertDirectSum.norm_le_of_forall_norm_sum_inner_self_le`: the norm is controlled by
  the finite partial sums of `∑ i, ⟪x i, x i⟫_A`, and conversely.
* `TauCeti.HilbertDirectSum.single`: the inclusion of a summand, a linear isometry, with
  `TauCeti.HilbertDirectSum.inner_single_left` and `TauCeti.HilbertDirectSum.inner_single_right`
  relating it to the coordinates.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1.
* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace TauCeti

/-- The Hilbert direct sum of a family `E i` of Hilbert C⋆-modules over `A`: the families `x`
with `x i : E i` for which `∑ i, ⟪x i, x i⟫_A` converges unconditionally in `A`, that is, the net
of its finite partial sums converges. For a C⋆-algebra `A` this is convergence in norm; it is
not the condition that `∑ i, ‖x i‖ ^ 2` converges. The inner product is
`⟪x, y⟫_A = ∑' i, ⟪x i, y i⟫_A` (`TauCeti.HilbertDirectSum.inner_def`). -/
structure HilbertDirectSum (A : Type*) {ι : Type*} (E : ι → Type*) [AddCommMonoid A]
    [TopologicalSpace A] [∀ i, Inner A (E i)] where
  /-- The family of coordinates of an element of the Hilbert direct sum. -/
  toFun : ∀ i, E i
  /-- The diagonal inner products of the coordinates are summable in `A`. -/
  summable_inner_self' : Summable fun i ↦ ⟪toFun i, toFun i⟫_A

namespace HilbertDirectSum

section Coe

variable {A ι : Type*} {E : ι → Type*} [AddCommMonoid A] [TopologicalSpace A]
  [∀ i, Inner A (E i)]

instance : DFunLike (HilbertDirectSum A E) ι E where
  coe := toFun
  coe_injective x y h := by cases x; cases y; congr

/-- Two elements of the Hilbert direct sum with the same coordinates are equal. -/
@[ext]
theorem ext {x y : HilbertDirectSum A E} (h : ∀ i, x i = y i) : x = y :=
  DFunLike.ext x y h

@[simp]
theorem coe_mk (f : ∀ i, E i) (hf : Summable fun i ↦ ⟪f i, f i⟫_A) :
    ⇑(mk f hf : HilbertDirectSum A E) = f :=
  (rfl)

/-- The defining condition of the Hilbert direct sum: the diagonal inner products of the
coordinates of an element are summable. -/
theorem summable_inner_self (x : HilbertDirectSum A E) : Summable fun i ↦ ⟪x i, x i⟫_A :=
  x.summable_inner_self'

end Coe

section Module

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  [∀ i, SMul A (E i)] [∀ i, Norm (E i)] [∀ i, CStarModule A (E i)]

/-! ### Zero, negation and scalar multiplication -/

private theorem summable_inner_smul_self (c : ℂ) (x : HilbertDirectSum A E) :
    Summable fun i ↦ ⟪c • x i, c • x i⟫_A :=
  ((x.summable_inner_self.const_smul (star c)).const_smul c).congr fun i ↦ by
    simp only [CStarModule.inner_smul_right_complex, CStarModule.inner_smul_left_complex]

instance : Zero (HilbertDirectSum A E) :=
  ⟨⟨0, by simp⟩⟩

instance : Neg (HilbertDirectSum A E) :=
  ⟨fun x ↦ ⟨-⇑x, by simpa using x.summable_inner_self⟩⟩

instance : SMul ℂ (HilbertDirectSum A E) :=
  ⟨fun c x ↦ ⟨c • ⇑x, by exact summable_inner_smul_self c x⟩⟩

instance : SMul ℕ (HilbertDirectSum A E) :=
  ⟨fun n x ↦ ⟨n • ⇑x, by
    simpa only [Pi.smul_apply, Nat.cast_smul_eq_nsmul] using summable_inner_smul_self (n : ℂ) x⟩⟩

instance : SMul ℤ (HilbertDirectSum A E) :=
  ⟨fun n x ↦ ⟨n • ⇑x, by
    simpa only [Pi.smul_apply, Int.cast_smul_eq_zsmul] using summable_inner_smul_self (n : ℂ) x⟩⟩

/-- The coefficient algebra acts on the Hilbert direct sum coordinatewise. -/
instance instSMulCoeff : SMul A (HilbertDirectSum A E) :=
  ⟨fun a x ↦ ⟨a • ⇑x, ((x.summable_inner_self.mul_right (star a)).mul_left a).congr
    fun i ↦ by
      simp only [Pi.smul_apply, CStarModule.inner_op_smul_right, CStarModule.inner_op_smul_left]⟩⟩

@[simp, norm_cast] theorem coe_zero : ⇑(0 : HilbertDirectSum A E) = 0 := (rfl)

@[simp, norm_cast] theorem coe_neg (x : HilbertDirectSum A E) : ⇑(-x) = -⇑x := (rfl)

@[simp, norm_cast]
theorem coe_smul (c : ℂ) (x : HilbertDirectSum A E) : ⇑(c • x) = c • ⇑x := (rfl)

/-- The coefficient algebra acts on the Hilbert direct sum coordinatewise. -/
@[simp, norm_cast]
theorem coe_smul_coeff (a : A) (x : HilbertDirectSum A E) : ⇑(a • x) = a • ⇑x := (rfl)

theorem zero_apply (i : ι) : (0 : HilbertDirectSum A E) i = 0 := (rfl)

theorem neg_apply (x : HilbertDirectSum A E) (i : ι) : (-x) i = -x i := (rfl)

theorem smul_apply (c : ℂ) (x : HilbertDirectSum A E) (i : ι) : (c • x) i = c • x i := (rfl)

theorem smul_coeff_apply (a : A) (x : HilbertDirectSum A E) (i : ι) : (a • x) i = a • x i :=
  (rfl)

variable [StarOrderedRing A]

/-! ### Summability of the inner products, and addition -/

/-- For two elements of the Hilbert direct sum the series `∑ i, ⟪x i, y i⟫_A` converges
unconditionally in norm. Its sum is the inner product `⟪x, y⟫_A`
(`TauCeti.HilbertDirectSum.hasSum_inner`). -/
theorem summable_inner (x y : HilbertDirectSum A E) : Summable fun i ↦ ⟪x i, y i⟫_A := by
  classical
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s₁, hs₁⟩ := summable_iff_vanishing_norm.mp x.summable_inner_self ε hε
  obtain ⟨s₂, hs₂⟩ := summable_iff_vanishing_norm.mp y.summable_inner_self ε hε
  refine ⟨s₁ ∪ s₂, fun t ht ↦ ?_⟩
  have h₁ := hs₁ t (ht.mono_right Finset.subset_union_left)
  have h₂ := hs₂ t (ht.mono_right Finset.subset_union_right)
  calc ‖∑ i ∈ t, ⟪x i, y i⟫_A‖
      ≤ √‖∑ i ∈ t, ⟪x i, x i⟫_A‖ * √‖∑ i ∈ t, ⟪y i, y i⟫_A‖ :=
        CStarModule.norm_sum_inner_le t x y
    _ < √ε * √ε :=
        mul_lt_mul'' (Real.sqrt_lt_sqrt (norm_nonneg _) h₁) (Real.sqrt_lt_sqrt (norm_nonneg _) h₂)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = ε := Real.mul_self_sqrt hε.le

private theorem summable_inner_add_self (x y : HilbertDirectSum A E) :
    Summable fun i ↦ ⟪x i + y i, x i + y i⟫_A :=
  ((x.summable_inner_self.add (y.summable_inner x)).add
    ((x.summable_inner y).add y.summable_inner_self)).congr fun i ↦ by
      simp only [CStarModule.inner_add_right, CStarModule.inner_add_left]

instance : Add (HilbertDirectSum A E) :=
  ⟨fun x y ↦ ⟨⇑x + ⇑y, by exact summable_inner_add_self x y⟩⟩

@[simp, norm_cast]
theorem coe_add (x y : HilbertDirectSum A E) : ⇑(x + y) = ⇑x + ⇑y := (rfl)

instance : Sub (HilbertDirectSum A E) :=
  ⟨fun x y ↦ ⟨⇑x - ⇑y, by
    simpa only [sub_eq_add_neg, coe_add, coe_neg] using (x + -y).summable_inner_self⟩⟩

@[simp, norm_cast]
theorem coe_sub (x y : HilbertDirectSum A E) : ⇑(x - y) = ⇑x - ⇑y := (rfl)

theorem add_apply (x y : HilbertDirectSum A E) (i : ι) : (x + y) i = x i + y i := (rfl)

theorem sub_apply (x y : HilbertDirectSum A E) (i : ι) : (x - y) i = x i - y i := (rfl)

instance : AddCommGroup (HilbertDirectSum A E) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub (fun _ _ ↦ rfl)
    fun _ _ ↦ rfl

instance : Module ℂ (HilbertDirectSum A E) :=
  DFunLike.coe_injective.module ℂ ⟨⟨DFunLike.coe, coe_zero⟩, coe_add⟩ coe_smul

/-! ### The Hilbert C⋆-module structure -/

/-- The norm of the Hilbert direct sum, `‖x‖ = √‖∑' i, ⟪x i, x i⟫_A‖`. -/
noncomputable instance instNorm : Norm (HilbertDirectSum A E) where
  norm x := √‖∑' i, ⟪x i, x i⟫_A‖

/-- The Hilbert direct sum of a family of Hilbert C⋆-modules over `A` is a Hilbert C⋆-module
over `A`, with inner product `⟪x, y⟫_A = ∑' i, ⟪x i, y i⟫_A` and the coordinatewise action. -/
noncomputable instance instCStarModule : CStarModule A (HilbertDirectSum A E) where
  inner x y := ∑' i, ⟪x i, y i⟫_A
  inner_add_right {x y z} := (x.summable_inner (y + z)).hasSum.unique <| by
    simpa only [add_apply, CStarModule.inner_add_right] using
      (x.summable_inner y).hasSum.add (x.summable_inner z).hasSum
  inner_self_nonneg {x} :=
    (x.summable_inner x).hasSum.nonneg fun _ ↦ CStarModule.inner_self_nonneg
  inner_self {x} := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have h0 := (hasSum_zero_iff_of_nonneg fun i ↦
      CStarModule.inner_self_nonneg (A := A) (x := x i)).mp (h ▸ (x.summable_inner x).hasSum)
    ext i
    exact CStarModule.inner_self.mp (congrFun h0 i)
  inner_op_smul_right {a x y} := (x.summable_inner (a • y)).hasSum.unique <| by
    simpa only [smul_coeff_apply, CStarModule.inner_op_smul_right] using
      (x.summable_inner y).hasSum.mul_left a
  inner_smul_right_complex {c x y} := (x.summable_inner (c • y)).hasSum.unique <| by
    simpa only [smul_apply, CStarModule.inner_smul_right_complex] using
      (x.summable_inner y).hasSum.const_smul c
  star_inner x y := ((y.summable_inner x).hasSum.unique <| by
    simpa only [CStarModule.star_inner] using (x.summable_inner y).hasSum.star).symm
  norm_eq_sqrt_norm_inner_self _ := rfl

/-- The inner product of the Hilbert direct sum is the sum of the inner products of the
coordinates. The series converges by `TauCeti.HilbertDirectSum.summable_inner`. -/
theorem inner_def (x y : HilbertDirectSum A E) : ⟪x, y⟫_A = ∑' i, ⟪x i, y i⟫_A := (rfl)

/-- The inner products of the coordinates of two elements of the Hilbert direct sum sum to their
inner product. -/
theorem hasSum_inner (x y : HilbertDirectSum A E) : HasSum (fun i ↦ ⟪x i, y i⟫_A) ⟪x, y⟫_A :=
  (x.summable_inner y).hasSum

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HilbertDirectSum A E) :=
  .ofCore (CStarModule.normedSpaceCore A)

noncomputable instance instNormedSpace : NormedSpace ℂ (HilbertDirectSum A E) :=
  .ofCore (CStarModule.normedSpaceCore A)

/-! ### Finite partial sums and coordinates -/

/-- The finite partial sums of `∑ i, ⟪x i, x i⟫_A` are bounded by its sum `⟪x, x⟫_A`. -/
theorem sum_inner_self_le (x : HilbertDirectSum A E) (s : Finset ι) :
    ∑ i ∈ s, ⟪x i, x i⟫_A ≤ ⟪x, x⟫_A :=
  sum_le_hasSum s (fun _ _ ↦ CStarModule.inner_self_nonneg) (hasSum_inner x x)

/-- The finite partial sums of `∑ i, ⟪x i, x i⟫_A` have norm at most `‖x‖ ^ 2`. -/
theorem norm_sum_inner_self_le (x : HilbertDirectSum A E) (s : Finset ι) :
    ‖∑ i ∈ s, ⟪x i, x i⟫_A‖ ≤ ‖x‖ ^ 2 := by
  rw [CStarModule.norm_sq_eq A]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg (x.sum_inner_self_le s)
    (Finset.sum_nonneg fun _ _ ↦ CStarModule.inner_self_nonneg)

/-- An element of the Hilbert direct sum has norm at most `C` as soon as every finite partial sum
of `∑ i, ⟪x i, x i⟫_A` has norm at most `C ^ 2`. -/
theorem norm_le_of_forall_norm_sum_inner_self_le {x : HilbertDirectSum A E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s : Finset ι, ‖∑ i ∈ s, ⟪x i, x i⟫_A‖ ≤ C ^ 2) : ‖x‖ ≤ C := by
  refine abs_le_of_sq_le_sq' ?_ hC |>.2
  rw [CStarModule.norm_sq_eq A]
  exact le_of_tendsto (hasSum_inner x x).norm (Eventually.of_forall h)

/-- Each coordinate of an element of the Hilbert direct sum has norm at most the norm of the
element. -/
theorem norm_apply_le_norm (x : HilbertDirectSum A E) (i : ι) : ‖x i‖ ≤ ‖x‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg x) |>.2
  simpa [CStarModule.norm_sq_eq A] using x.norm_sum_inner_self_le {i}

end Module

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  [∀ i, SMul A (E i)] [∀ i, CStarModule A (E i)]

/-! ### Inclusions of the summands -/

section Single

variable [DecidableEq ι]

omit [StarOrderedRing A] in
/-- A family supported at the index `i`, with value `v` there, pairs with any family `x` to
`⟪v, x i⟫_A`. -/
private theorem hasSum_inner_single (i : ι) (v : E i) (x : ∀ j, E j) :
    HasSum (fun j ↦ ⟪Pi.single i v j, x j⟫_A) ⟪v, x i⟫_A := by
  convert hasSum_single (f := fun j ↦ ⟪Pi.single i v j, x j⟫_A) i fun j hj ↦ ?_ using 1
  · rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj, CStarModule.inner_zero_left]

/-- The inclusion of the `i`-th summand into the Hilbert direct sum, as a linear isometry:
`single i v` has `i`-th coordinate `v` and all other coordinates zero. -/
noncomputable def single (i : ι) : E i →ₗᵢ[ℂ] HilbertDirectSum A E where
  toFun v := ⟨Pi.single i v, (hasSum_inner_single i v (Pi.single i v)).summable⟩
  map_add' v w := DFunLike.coe_injective (Pi.single_add i v w)
  map_smul' c v := DFunLike.coe_injective (Pi.single_smul i c v)
  norm_map' v := CStarModule.norm_eq_of_inner_self_eq (A := A) <|
    (hasSum_inner _ _).unique (by simpa using hasSum_inner_single i v (Pi.single i v))

@[simp]
theorem coe_single (i : ι) (v : E i) :
    ⇑(single i v : HilbertDirectSum A E) = Pi.single i v :=
  (rfl)

/-- Pairing with the inclusion of the `i`-th summand on the left reads off the `i`-th
coordinate: the inclusion is adjoint to the coordinate projection. -/
@[simp]
theorem inner_single_left (i : ι) (v : E i) (x : HilbertDirectSum A E) :
    ⟪single i v, x⟫_A = ⟪v, x i⟫_A :=
  (hasSum_inner (single i v) x).unique (hasSum_inner_single i v x)

/-- Pairing with the inclusion of the `i`-th summand on the right reads off the `i`-th
coordinate. -/
@[simp]
theorem inner_single_right (i : ι) (v : E i) (x : HilbertDirectSum A E) :
    ⟪x, single i v⟫_A = ⟪x i, v⟫_A := by
  rw [← CStarModule.star_inner (A := A) (single i v) x, inner_single_left,
    CStarModule.star_inner]

/-- The inclusions of the summands commute with the action of the coefficient algebra. -/
theorem single_smul_coeff (i : ι) (a : A) (v : E i) :
    (single i (a • v) : HilbertDirectSum A E) = a • single i v := by
  ext j
  exact (Pi.apply_single (fun _ w ↦ a • w)
    (fun j ↦ (CStarModule.distribSMul A (E j)).smul_zero a) i v j).symm

end Single

/-! ### Completeness -/

section Complete

/-- If a family `F k` of elements of the Hilbert direct sum is eventually bounded by `C` and
converges coordinatewise to a family `f`, then the finite partial sums of `∑ i, ⟪f i, f i⟫_A`
have norm at most `C ^ 2`. -/
private theorem norm_sum_inner_self_le_of_tendsto {κ : Type*} {l : Filter κ} [l.NeBot] {C : ℝ}
    {F : κ → HilbertDirectSum A E} (hCF : ∀ᶠ k in l, ‖F k‖ ≤ C) {f : ∀ i, E i}
    (hf : ∀ i, Tendsto (fun k ↦ F k i) l (𝓝 (f i))) (s : Finset ι) :
    ‖∑ i ∈ s, ⟪f i, f i⟫_A‖ ≤ C ^ 2 := by
  let _ : ∀ i, NormedSpace ℂ (E i) := fun i ↦ .ofCore (CStarModule.normedSpaceCore A)
  have hlim : Tendsto (fun k ↦ ‖∑ i ∈ s, ⟪F k i, F k i⟫_A‖) l (𝓝 ‖∑ i ∈ s, ⟪f i, f i⟫_A‖) :=
    (tendsto_finsetSum s fun i _ ↦
      (CStarModule.continuous_inner (A := A) (E := E i)).tendsto (f i, f i) |>.comp
        ((hf i).prodMk_nhds (hf i))).norm
  refine le_of_tendsto hlim (hCF.mono fun k hk ↦ ?_)
  exact ((F k).norm_sum_inner_self_le s).trans (pow_le_pow_left₀ (norm_nonneg _) hk 2)

/-- The coordinatewise limit of a Cauchy sequence in the Hilbert direct sum satisfies the
summability condition defining the Hilbert direct sum. -/
private theorem summable_inner_self_of_tendsto {u : ℕ → HilbertDirectSum A E} (hu : CauchySeq u)
    {f : ∀ i, E i} (hf : ∀ i, Tendsto (fun n ↦ u n i) atTop (𝓝 (f i))) :
    Summable fun i ↦ ⟪f i, f i⟫_A := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have hη : 0 < √ε / 3 := by positivity
  -- Up to `√ε / 3`, the limit `f` is the term `u N`, uniformly over finite sets of indices.
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hu (√ε / 3) hη
  have hfar (t : Finset ι) : √‖∑ i ∈ t, ⟪f i - u N i, f i - u N i⟫_A‖ ≤ √ε / 3 := by
    refine Real.sqrt_le_iff.mpr ⟨hη.le, ?_⟩
    refine norm_sum_inner_self_le_of_tendsto (F := fun n ↦ u n - u N) ?_
      (fun i ↦ by simpa using (hf i).sub_const (u N i)) t
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa [dist_eq_norm] using (hN n hn).le
  -- The tails of the series of `u N` are small.
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (u N).summable_inner_self ((√ε / 3) ^ 2)
    (by positivity)
  refine ⟨s, fun t ht ↦ ?_⟩
  have hnear : √‖∑ i ∈ t, ⟪u N i, u N i⟫_A‖ ≤ √ε / 3 :=
    Real.sqrt_le_iff.mpr ⟨hη.le, (hs t ht).le⟩
  have htri := CStarModule.sqrt_norm_sum_inner_add_self_le (A := A) t (fun i ↦ f i - u N i)
    fun i ↦ u N i
  simp only [sub_add_cancel] at htri
  refine (Real.sqrt_lt' (Real.sqrt_pos.mpr hε)).mp ?_ |>.trans_eq (Real.sq_sqrt hε.le)
  linarith [Real.sqrt_pos.mpr hε, hfar t]

/-- A Cauchy sequence in the Hilbert direct sum which converges coordinatewise to an element of
the Hilbert direct sum converges to it in norm. -/
private theorem tendsto_of_tendsto_apply {u : ℕ → HilbertDirectSum A E} (hu : CauchySeq u)
    {x : HilbertDirectSum A E} (hx : ∀ i, Tendsto (fun n ↦ u n i) atTop (𝓝 (x i))) :
    Tendsto u atTop (𝓝 x) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : ‖x - u n‖ ≤ ε / 2 := by
    refine norm_le_of_forall_norm_sum_inner_self_le (half_pos hε).le fun s ↦ ?_
    refine norm_sum_inner_self_le_of_tendsto (F := fun m ↦ u m - u n) ?_
      (fun i ↦ by simpa using (hx i).sub_const (u n i)) s
    filter_upwards [eventually_ge_atTop N] with m hm
    simpa [dist_eq_norm] using (hN m hm n hn).le
  rw [dist_comm, dist_eq_norm]
  exact hle.trans_lt (half_lt_self hε)

/-- The Hilbert direct sum of complete Hilbert C⋆-modules is complete. -/
instance instCompleteSpace [∀ i, CompleteSpace (E i)] : CompleteSpace (HilbertDirectSum A E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hlip (i : ι) : LipschitzWith 1 fun x : HilbertDirectSum A E ↦ x i :=
    LipschitzWith.mk_one fun x y ↦ by simpa [dist_eq_norm] using (x - y).norm_apply_le_norm i
  choose f hf using fun i ↦
    cauchySeq_tendsto_of_complete ((hlip i).uniformContinuous.comp_cauchySeq hu)
  exact ⟨⟨f, summable_inner_self_of_tendsto hu hf⟩, tendsto_of_tendsto_apply hu hf⟩

end Complete

end HilbertDirectSum

end TauCeti
