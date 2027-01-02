/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Completion
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.Sub.Unbundled.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.GroupCompletion
public import TauCeti.Algebra.Order.Antidiag.Prod
public import TauCeti.Topology.MetricSpace.Ultra.Completion
import TauCeti.Data.Int.MulPred
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# Bounded bilinear maps and infinite sums in normed and ultrametric modules

A series of rank-one operators `∑ᵢ fᵢ ⊗ yᵢ` into a complete space defines a continuous linear map
when `∑ᵢ ‖fᵢ‖ ‖yᵢ‖ < ∞` (`Summable.exists_hasSum_smul`).

A map bounded by a product of norms takes two cofinite-null families to a cofinite-null family
on the product index. In a complete ultrametric target this gives summability; when the map is
bilinear, passage to the completion gives double-sum and Cauchy-product identities without
completeness, either in an ultrametric target or for norm-summable families in any seminormed target
(`TauCeti.hasSum_bilinear_of_summable_norm`,
`TauCeti.hasSum_sum_bilinear_antidiagonal_of_summable_norm`,
`TauCeti.hasSum_sum_bilinear_range_of_summable_norm`). In the sum identities, the bilinear map is
inferred from its norm bound. The scalar ring need not carry a norm, and neither source module needs
to be complete or ultrametric. The double-sum argument follows `HasSum.mul_eq` in
`Mathlib.Topology.Algebra.InfiniteSum.Ring`, with bounded bilinear maps in place of multiplication.
Over an additive group index, such as the exponents of bilateral Laurent series, the fibres of
addition are infinite; in a complete target they can still be summed, which gives the Cauchy
product `∑' m, B (f m) (g (n - m))`.

Under a bounded scalar action, the pointwise scalar multiples `f i • g j` of two cofinite-null
families form a cofinite-null family on the product index. Consequently, over a complete ultrametric
module this family is summable whenever `f` and `g` are, and so is the Cauchy product induced by
the scalar action. If the action is moreover a module structure, then completeness is not needed:
passing to the completion shows that the double sum of two families with sums `a` and `b` is
`a • b`, and grouping it by the antidiagonals of an additive index type gives the corresponding
Cauchy-product formula. The `tsum` forms of these identities assume the module is Hausdorff
(stated as `T0Space`, which is equivalent for seminormed groups). Without any ultrametric
hypothesis, the product double sum also holds whenever both series are summable in norm
(`HasSum.smul_of_summable_norm`). Over a canonically ordered index type with ordered subtraction
and finite initial intervals `Finset.Iic`, grouping by addition fibers gives weighted norm
summability (`TauCeti.summable_norm_sum_smul_Iic_mul`) and the `Finset.Iic` Cauchy-product
`HasSum` identity (`HasSum.sum_smul_Iic_of_summable_norm`).

The joint-decay statement is stronger than continuity of scalar multiplication at zero: cofinite
decay on a product index requires all but finitely many pairs to be small.

The summation API parallels Mathlib's nonarchimedean ring results
`HasSum.mul_of_nonarchimedean` (whose passage to the completion we follow) and
`Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal`, reusing the generic module and
fiberwise-summation interfaces.

For bilateral Laurent series `∑ₙ f(n) uⁿ` over a field, shifting the coefficients by `k` places
multiplies the sum by `uᵏ`. The Cauchy product `∑' m, f(m) g(n - m)` of the coefficients
sums to the product of the two series over a complete normed field when both series converge
absolutely, and over a complete ultrametric normed field whenever both series converge. In such
a field the Cauchy product of two convergent bilateral series converges to the product of their
sums, its moments `∑ n h(n)` and `∑ (n (n - 1) / 2) h(n)` obey the Leibniz rule, and multipliers
of norm at most one preserve summability.

Specializing the norm-summable bilinear Cauchy products to continuous-linear-map evaluation gives
`HasSum.sum_clm_apply_antidiagonal_of_summable_norm` and
`HasSum.sum_clm_apply_range_of_summable_norm` without any ultrametric or completeness hypothesis.

Let the coefficients `c` be summable in norm, let the norm of one coefficient `c k₀` exceed the sum
of the norms of the others, and let `σ k₀` be surjective. Then a bounded function `y` for which the
series `∑ k, c k • y (σ k x)` converges to `0` at every `x` is zero
(`Summable.eq_zero_of_hasSum_smul_comp_of_tsum_norm_lt`).

For a sequence `g` in a real Banach space, convergence of `∑_d ‖g(d)‖ / √d` gives convergence of
`∑_d g(d) / d` (`TauCeti.summable_inv_smul_of_summable_norm_div_sqrt`), by comparison of the
weights `1 / d ≤ 1 / √d`. For real weights `w` and a family `h` in a real Banach space,
convergence of `∑ w` and of `∑ ‖h‖² w` gives convergence of `∑ w • h`
(`Summable.smul_of_summable_norm_sq_mul`). For real weights `c`, regarded as real or complex
scalars, the series of norms `∑ ‖c • v‖` converges if and only if `∑ c ‖v‖` converges
(`summable_norm_ofReal_smul_iff`).
-/

public section

/-- A series `∑ᵢ fᵢ ⊗ yᵢ` of rank-one operators into a complete space with `∑ᵢ ‖fᵢ‖ ‖yᵢ‖ < ∞`
defines a continuous linear map. -/
theorem Summable.exists_hasSum_smul {𝕜 ι E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] {f : ι → StrongDual 𝕜 E} {y : ι → F}
    (h : Summable fun i ↦ ‖f i‖ * ‖y i‖) :
    ∃ T : E →L[𝕜] F, ∀ x, HasSum (fun i ↦ f i x • y i) (T x) := by
  have hsum : Summable fun i ↦ (f i).smulRight (y i) :=
    h.of_norm_bounded fun i ↦ (ContinuousLinearMap.norm_smulRight_apply (f i) (y i)).le
  exact ⟨_, fun x ↦ hasSum_apply hsum.hasSum x⟩

/-- For real weights `c`, of any sign, the series of norms `∑ᵢ ‖cᵢ • vᵢ‖` converges if and only if
`∑ᵢ cᵢ ‖vᵢ‖` converges. In a complete normed space `Summable.of_norm` then gives summability of
`∑ᵢ cᵢ • vᵢ`. -/
theorem summable_norm_ofReal_smul_iff {𝕜 ι E : Type*} [RCLike 𝕜] [SeminormedAddGroup E] [SMul 𝕜 E]
    [NormSMulClass 𝕜 E] {c : ι → ℝ} {v : ι → E} :
    (Summable fun i ↦ ‖(c i : 𝕜) • v i‖) ↔ Summable fun i ↦ c i * ‖v i‖ := by
  rw [← summable_abs_iff (f := fun i ↦ c i * ‖v i‖)]
  simp only [norm_smul, RCLike.norm_ofReal, abs_mul, abs_norm]

namespace TauCeti

open Filter
open scoped BigOperators Topology

section Bilinear

variable {R E F G ι κ : Type*}

section Decay

variable [SeminormedAddGroup E] [SeminormedAddGroup F] [SeminormedAddGroup G]

/-- A map bounded by a product of norms takes two cofinite-null families to a
jointly cofinite-null family. No additivity or ultrametric hypothesis is needed. -/
theorem tendsto_bilinear_cofinite_nhds_zero (B : E → F → G) {C : ℝ}
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖)
    {f : ι → E} {g : κ → F} (hf : Tendsto f cofinite (𝓝 0))
    (hg : Tendsto g cofinite (𝓝 0)) :
    Tendsto (fun ij : ι × κ ↦ B (f ij.1) (g ij.2)) cofinite (𝓝 0) := by
  have hprod := tendsto_mul_cofinite_nhds_zero
    (by simpa using hf.norm) (by simpa using hg.norm)
  apply squeeze_zero_norm (fun ij : ι × κ ↦ hB (f ij.1) (g ij.2))
  simpa only [mul_assoc, mul_zero] using hprod.const_mul C

end Decay

variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [SeminormedAddCommGroup G] [IsUltrametricDist G]

/-- Two summable families have a summable family of bilinear images in a complete
ultrametric target. The norm bound, rather than additivity, gives summability. -/
theorem summable_bilinear_of_nonarchimedean [CompleteSpace G]
    (B : E → F → G) {C : ℝ} (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖)
    {f : ι → E} {g : κ → F} (hf : Summable f) (hg : Summable g) :
    Summable fun ij : ι × κ ↦ B (f ij.1) (g ij.2) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <|
    tendsto_bilinear_cofinite_nhds_zero B hB hf.tendsto_cofinite_zero hg.tendsto_cofinite_zero

section Summability

variable (B : E → F → G) {C : ℝ} (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖)

include hB

variable {A : Type*} [Add A] [Finset.HasAntidiagonal A]

/-- The antidiagonal Cauchy product is summable under a bilinear norm bound.
Additivity of the map is not needed for this assertion. -/
theorem summable_sum_bilinear_antidiagonal_of_nonarchimedean [CompleteSpace G]
    {f : A → E} {g : A → F} (hf : Summable f) (hg : Summable g) :
    Summable fun n ↦ ∑ ij ∈ Finset.antidiagonal n, B (f ij.1) (g ij.2) := by
  simp_rw [← Finset.tsum_subtype (L := .unconditional _)]
  have hsigma := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr
    (summable_bilinear_of_nonarchimedean B hB hf hg)
  exact hsigma.sigma' fun n ↦ (hasSum_fintype _).summable

/-- The usual natural-number Cauchy product is summable under a bilinear norm bound. -/
theorem summable_sum_bilinear_range_of_nonarchimedean [CompleteSpace G]
    {f : ℕ → E} {g : ℕ → F} (hf : Summable f) (hg : Summable g) :
    Summable fun n ↦ ∑ k ∈ Finset.range (n + 1), B (f k) (g (n - k)) := by
  simp_rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun k l ↦ B (f k) (g l)]
  exact summable_sum_bilinear_antidiagonal_of_nonarchimedean B hB hf hg

end Summability

section BilinearIdentities

variable [CommRing R] [Module R E] [Module R F] [Module R G]
variable {B : E →ₗ[R] F →ₗ[R] G} {C : ℝ}
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖)

include hB

omit [IsUltrametricDist G] in
private theorem hasSum_bilinear_of_summable_toCompl
    {f : ι → E} {g : κ → F} {a : E} {b : F} (hf : HasSum f a) (hg : HasSum g b)
    (hfg : Summable fun ij : ι × κ ↦ UniformSpace.Completion.toCompl (B (f ij.1) (g ij.2))) :
    HasSum (fun ij : ι × κ ↦ B (f ij.1) (g ij.2)) (B a b) := by
  let c := UniformSpace.Completion.toCompl (α := G)
  have hright (x : E) : HasSum (fun j ↦ c (B x (g j))) (c (B x b)) :=
    ((B x |>.mkContinuous (C * ‖x‖) (hB x)).hasSum hg).map c
      UniformSpace.Completion.continuous_toCompl
  have hleft : HasSum (fun i ↦ c (B (f i) b)) (c (B a b)) :=
    ((B.flip b |>.mkContinuous (C * ‖b‖)
      (fun x ↦ by simpa only [LinearMap.flip_apply, mul_right_comm] using hB x b)).hasSum hf).map
      c UniformSpace.Completion.continuous_toCompl
  have hsum : HasSum (fun ij : ι × κ ↦ c (B (f ij.1) (g ij.2))) (c (B a b)) :=
    (hleft.unique (hfg.hasSum.prod_fiberwise (fun i ↦ hright (f i)))) ▸ hfg.hasSum
  rw [← hasSum_iff_hasSum_compl]
  simpa only [Function.comp_def, c, UniformSpace.Completion.toCompl_apply] using hsum

/-- A bounded bilinear map commutes with two sums in an ultrametric target,
with the sum taken over the product index. -/
theorem hasSum_bilinear_of_nonarchimedean
    {f : ι → E} {g : κ → F} {a : E} {b : F} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun ij : ι × κ ↦ B (f ij.1) (g ij.2)) (B a b) := by
  refine hasSum_bilinear_of_summable_toCompl hB hf hg ?_
  refine summable_bilinear_of_nonarchimedean (C := C)
    (fun x y ↦ UniformSpace.Completion.toCompl (B x y)) (fun x y ↦ ?_) hf.summable hg.summable
  simpa only [UniformSpace.Completion.toCompl_apply, UniformSpace.Completion.norm_coe] using hB x y

omit [IsUltrametricDist G] in
/-- A bounded bilinear map commutes with two norm-summable infinite sums, with the sum taken over
the product index. Neither source module nor the target needs to be complete. -/
theorem hasSum_bilinear_of_summable_norm
    {f : ι → E} {g : κ → F} {a : E} {b : F} (hf : HasSum f a) (hg : HasSum g b)
    (hfn : Summable fun i ↦ ‖f i‖) (hgn : Summable fun j ↦ ‖g j‖) :
    HasSum (fun ij : ι × κ ↦ B (f ij.1) (g ij.2)) (B a b) := by
  refine hasSum_bilinear_of_summable_toCompl hB hf hg ?_
  let C' : ℝ := max C 0
  refine .of_norm_bounded
    ((hfn.mul_left C').mul_of_nonneg hgn
      (fun i ↦ mul_nonneg (le_max_right C 0) (norm_nonneg (f i)))
      (fun j ↦ norm_nonneg (g j))) fun ij ↦ ?_
  rw [UniformSpace.Completion.toCompl_apply, UniformSpace.Completion.norm_coe]
  exact (hB (f ij.1) (g ij.2)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)) (norm_nonneg _))

/-- Evaluating a bounded bilinear map on two infinite sums equals its double sum. -/
theorem bilinear_tsum_tsum_of_nonarchimedean [T0Space G]
    {f : ι → E} {g : κ → F} (hf : Summable f) (hg : Summable g) :
    B (∑' i, f i) (∑' j, g j) = ∑' ij : ι × κ, B (f ij.1) (g ij.2) :=
  (hasSum_bilinear_of_nonarchimedean hB hf.hasSum hg.hasSum).tsum_eq.symm

section CauchyProduct

variable {A : Type*} [Add A] [Finset.HasAntidiagonal A]

/-- Grouping a bilinear double sum by antidiagonals preserves its sum. -/
theorem hasSum_sum_bilinear_antidiagonal_of_nonarchimedean
    {f : A → E} {g : A → F} {a : E} {b : F} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun n ↦ ∑ ij ∈ Finset.antidiagonal n, B (f ij.1) (g ij.2)) (B a b) := by
  have hsigma := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr
    (hasSum_bilinear_of_nonarchimedean hB hf hg)
  exact hsigma.sigma fun n ↦ Finset.hasSum (Finset.antidiagonal n)
    fun ij ↦ B (f ij.1) (g ij.2)

omit [IsUltrametricDist G] in
/-- Grouping a norm-summable bilinear double sum by antidiagonals preserves its sum. -/
theorem hasSum_sum_bilinear_antidiagonal_of_summable_norm
    {f : A → E} {g : A → F} {a : E} {b : F} (hf : HasSum f a) (hg : HasSum g b)
    (hfn : Summable fun n ↦ ‖f n‖) (hgn : Summable fun n ↦ ‖g n‖) :
    HasSum (fun n ↦ ∑ ij ∈ Finset.antidiagonal n, B (f ij.1) (g ij.2)) (B a b) := by
  have hsigma := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr
    (hasSum_bilinear_of_summable_norm hB hf hg hfn hgn)
  exact hsigma.sigma fun n ↦ Finset.hasSum (Finset.antidiagonal n)
    fun ij ↦ B (f ij.1) (g ij.2)

/-- The bilinear Cauchy-product formula for an additive index type. -/
theorem bilinear_tsum_tsum_eq_tsum_sum_antidiagonal_of_nonarchimedean
    [T0Space G] {f : A → E} {g : A → F}
    (hf : Summable f) (hg : Summable g) :
    B (∑' n, f n) (∑' n, g n) =
      ∑' n, ∑ ij ∈ Finset.antidiagonal n, B (f ij.1) (g ij.2) :=
  (hasSum_sum_bilinear_antidiagonal_of_nonarchimedean hB hf.hasSum hg.hasSum).tsum_eq.symm

end CauchyProduct

/-- The bilinear Cauchy product over an additive group index, such as the coefficients of a
product of two bilateral Laurent series. The fibres of addition are infinite, so the target is
assumed complete. -/
theorem hasSum_tsum_bilinear_sub_of_nonarchimedean [CompleteSpace G] {A : Type*} [AddCommGroup A]
    {f : A → E} {g : A → F} {a : E} {b : F} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun n ↦ ∑' m, B (f m) (g (n - m))) (B a b) := by
  let e : A × A ≃ A × A :=
    { toFun := fun p ↦ (p.2, p.1 - p.2)
      invFun := fun p ↦ (p.1 + p.2, p.1)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  have h := e.hasSum_iff.mpr (hasSum_bilinear_of_nonarchimedean hB hf hg)
  exact h.prod_fiberwise fun n ↦ (h.summable.prod_factor n).hasSum

/-- The natural-number bilinear Cauchy product sums to the image of the two sums. -/
theorem hasSum_sum_bilinear_range_of_nonarchimedean
    {f : ℕ → E} {g : ℕ → F} {a : E} {b : F} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun n ↦ ∑ k ∈ Finset.range (n + 1), B (f k) (g (n - k))) (B a b) := by
  simp_rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun k l ↦ B (f k) (g l)]
  exact hasSum_sum_bilinear_antidiagonal_of_nonarchimedean hB hf hg

omit [IsUltrametricDist G] in
/-- The natural-number bilinear Cauchy product of two norm-summable sequences sums to the image of
the two sums. -/
theorem hasSum_sum_bilinear_range_of_summable_norm
    {f : ℕ → E} {g : ℕ → F} {a : E} {b : F} (hf : HasSum f a) (hg : HasSum g b)
    (hfn : Summable fun n ↦ ‖f n‖) (hgn : Summable fun n ↦ ‖g n‖) :
    HasSum (fun n ↦ ∑ k ∈ Finset.range (n + 1), B (f k) (g (n - k))) (B a b) := by
  simp_rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun k l ↦ B (f k) (g l)]
  exact hasSum_sum_bilinear_antidiagonal_of_summable_norm hB hf hg hfn hgn

/-- The natural-number bilinear Cauchy-product formula. -/
theorem bilinear_tsum_tsum_eq_tsum_sum_range_of_nonarchimedean
    [T0Space G] {f : ℕ → E} {g : ℕ → F}
    (hf : Summable f) (hg : Summable g) :
    B (∑' n, f n) (∑' n, g n) =
      ∑' n, ∑ k ∈ Finset.range (n + 1), B (f k) (g (n - k)) := by
  simp_rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun k l ↦ B (f k) (g l)]
  exact bilinear_tsum_tsum_eq_tsum_sum_antidiagonal_of_nonarchimedean hB hf hg

end BilinearIdentities

end Bilinear

variable {R M : Type*}

private theorem norm_smul_le_one_mul [SeminormedAddGroup R] [SeminormedAddGroup M]
    [SMulZeroClass R M] [IsBoundedSMul R M] (x : R) (y : M) :
    ‖x • y‖ ≤ 1 * ‖x‖ * ‖y‖ := by
  simpa only [one_mul] using norm_smul_le x y

/-- If two normed families tend to zero cofinitely, then their pointwise scalar multiples, indexed
by pairs, also tend to zero cofinitely. -/
theorem _root_.Filter.Tendsto.smul_cofinite_nhds_zero [SeminormedAddGroup R] [SeminormedAddGroup M]
    [SMulZeroClass R M] [IsBoundedSMul R M] {α β : Type*} {f : α → R} {g : β → M}
    (hf : Tendsto f cofinite (𝓝 0)) (hg : Tendsto g cofinite (𝓝 0)) :
    Tendsto (fun ij : α × β ↦ f ij.1 • g ij.2) cofinite (𝓝 0) :=
  tendsto_bilinear_cofinite_nhds_zero (· • ·) (C := 1)
    norm_smul_le_one_mul hf hg

section Iic

variable {Γ : Type*} [AddCommSemigroup Γ] [PartialOrder Γ] [CanonicallyOrderedAdd Γ]
  [Sub Γ] [OrderedSub Γ] [AddLeftReflectLE Γ] [LocallyFiniteOrderBot Γ]

/-- Under a bounded scalar action and a nonnegative submultiplicative weight `w`, weighted norm
summability of two families implies weighted norm summability of their Cauchy convolution over
`Finset.Iic`. -/
theorem summable_norm_sum_smul_Iic_mul [SeminormedAddGroup R] [SeminormedAddCommGroup M]
    [SMulZeroClass R M] [IsBoundedSMul R M] {f : Γ → R} {g : Γ → M} {w : Γ → ℝ}
    (hf : Summable fun k ↦ ‖f k‖ * w k) (hg : Summable fun l ↦ ‖g l‖ * w l)
    (hw₀ : ∀ n, 0 ≤ w n) (hw : ∀ k l, w (k + l) ≤ w k * w l) :
    Summable fun n ↦ ‖∑ k ∈ Finset.Iic n, f k • g (n - k)‖ * w n := by
  have hmajor : Summable fun n : Γ ↦
      ∑ k ∈ Finset.Iic n, (‖f k‖ * w k) * (‖g (n - k)‖ * w (n - k)) := by
    have hsigma := (Finset.sigmaIicEquivProd (α := Γ)).summable_iff.mpr
      (hf.mul_of_nonneg hg (fun k ↦ mul_nonneg (norm_nonneg _) (hw₀ k))
        (fun l ↦ mul_nonneg (norm_nonneg _) (hw₀ l)))
    convert hsigma.sigma' (fun _ ↦ (hasSum_fintype _).summable) with n
    simp [tsum_fintype, ← Finset.sum_coe_sort (Finset.Iic n)]
  refine hmajor.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (hw₀ n)) fun n ↦ ?_
  have hsum_le : ‖∑ k ∈ Finset.Iic n, f k • g (n - k)‖ ≤
      ∑ k ∈ Finset.Iic n, ‖f k‖ * ‖g (n - k)‖ :=
    (norm_sum_le (Finset.Iic n) fun k ↦ f k • g (n - k)).trans
      (Finset.sum_le_sum fun k _ ↦ norm_smul_le (f k) (g (n - k)))
  calc ‖∑ k ∈ Finset.Iic n, f k • g (n - k)‖ * w n
      ≤ (∑ k ∈ Finset.Iic n, ‖f k‖ * ‖g (n - k)‖) * w n :=
        mul_le_mul_of_nonneg_right hsum_le (hw₀ n)
    _ = ∑ k ∈ Finset.Iic n, ‖f k‖ * ‖g (n - k)‖ * w n := Finset.sum_mul _ _ _
    _ ≤ ∑ k ∈ Finset.Iic n, (‖f k‖ * w k) * (‖g (n - k)‖ * w (n - k)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hwk : w n ≤ w k * w (n - k) :=
          (congrArg w (add_tsub_cancel_of_le (Finset.mem_Iic.1 hk)).symm).trans_le (hw k (n - k))
        calc ‖f k‖ * ‖g (n - k)‖ * w n
            ≤ ‖f k‖ * ‖g (n - k)‖ * (w k * w (n - k)) :=
              mul_le_mul_of_nonneg_left hwk (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = (‖f k‖ * w k) * (‖g (n - k)‖ * w (n - k)) := by ring

/-- Under a bounded scalar action, the `Finset.Iic` Cauchy convolution of two norm-summable
families is norm-summable. -/
theorem summable_norm_sum_smul_Iic_of_summable_norm [SeminormedAddGroup R]
    [SeminormedAddCommGroup M] [SMulZeroClass R M] [IsBoundedSMul R M]
    {f : Γ → R} {g : Γ → M} (hf : Summable fun k ↦ ‖f k‖) (hg : Summable fun l ↦ ‖g l‖) :
    Summable fun n ↦ ‖∑ k ∈ Finset.Iic n, f k • g (n - k)‖ := by
  simpa only [mul_one] using summable_norm_sum_smul_Iic_mul (w := fun _ ↦ 1)
    (by simpa only [mul_one] using hf) (by simpa only [mul_one] using hg)
    (fun _ ↦ zero_le_one) (fun _ _ ↦ by simp)

end Iic

variable [SeminormedAddCommGroup M] [IsUltrametricDist M]

section SMul

variable [SeminormedAddCommGroup R] [SMulZeroClass R M] [IsBoundedSMul R M] [CompleteSpace M]

/-- In a complete ultrametric normed group with a bounded scalar action, the pointwise scalar
multiples of two summable families are summable on the product index. -/
theorem _root_.Summable.smul_of_nonarchimedean {α β : Type*} {f : α → R} {g : β → M}
    (hf : Summable f) (hg : Summable g) :
    Summable fun ij : α × β ↦ f ij.1 • g ij.2 :=
  summable_bilinear_of_nonarchimedean (· • ·) (C := 1)
    norm_smul_le_one_mul hf hg

variable {A : Type*} [Add A] [Finset.HasAntidiagonal A]

/-- In a complete ultrametric normed group with a bounded scalar action, the antidiagonal Cauchy
product of two summable families is summable. -/
theorem _root_.Summable.sum_smul_antidiagonal_of_nonarchimedean {f : A → R} {g : A → M}
    (hf : Summable f) (hg : Summable g) :
    Summable fun n ↦ ∑ ij ∈ Finset.antidiagonal n, f ij.1 • g ij.2 :=
  summable_sum_bilinear_antidiagonal_of_nonarchimedean (· • ·) (C := 1)
    norm_smul_le_one_mul hf hg

/-- In a complete ultrametric normed group with a bounded scalar action, the usual natural-number
Cauchy product of two summable families is summable. -/
theorem _root_.Summable.sum_smul_range_of_nonarchimedean {f : ℕ → R} {g : ℕ → M}
    (hf : Summable f) (hg : Summable g) :
    Summable fun n ↦ ∑ k ∈ Finset.range (n + 1), f k • g (n - k) :=
  summable_sum_bilinear_range_of_nonarchimedean (· • ·) (C := 1)
    norm_smul_le_one_mul hf hg

end SMul

section Module

variable [SeminormedRing R] [Module R M] [IsBoundedSMul R M]

omit [IsUltrametricDist M] in
private theorem norm_lsmul_le (r : R) (m : M) :
    ‖(Algebra.lsmul ℤ ℤ M : R →ₐ[ℤ] Module.End ℤ M).toLinearMap r m‖ ≤
      1 * ‖r‖ * ‖m‖ := by
  simpa only [AlgHom.toLinearMap_apply, Algebra.lsmul_apply, one_mul] using norm_smul_le r m

omit [IsUltrametricDist M] in
/-- Scalar multiplication distributes over two absolutely summable `HasSum` series in a seminormed
module with a bounded scalar action, without requiring completeness of `M`. -/
theorem _root_.HasSum.smul_of_summable_norm {α β : Type*} {f : α → R} {g : β → M} {a : R}
    {b : M} (hf : HasSum f a) (hg : HasSum g b)
    (hf_norm : Summable fun i ↦ ‖f i‖) (hg_norm : Summable fun j ↦ ‖g j‖) :
    HasSum (fun ij : α × β ↦ f ij.1 • g ij.2) (a • b) := by
  classical
  have habs : Summable fun ij : α × β ↦ ‖f ij.1 • g ij.2‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_smul_le _ _)
      (hf_norm.mul_of_nonneg hg_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  refine hasSum_of_subseq_of_summable habs (p := atTop)
    (s := fun s : Finset α × Finset β ↦ s.1 ×ˢ s.2) tendsto_finsetProd_atTop ?_
  have hrect (s : Finset α × Finset β) :
      ∑ ij ∈ s.1 ×ˢ s.2, f ij.1 • g ij.2 = (∑ i ∈ s.1, f i) • (∑ j ∈ s.2, g j) := by
    rw [Finset.sum_product, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.smul_sum (r := f i) (s := s.2) (f := g)).symm
  simp_rw [hrect, ← prod_atTop_atTop_eq]
  exact (hf.comp tendsto_fst).smul (hg.comp tendsto_snd)

omit [IsUltrametricDist M] in
/-- Cauchy-product `HasSum` over `Finset.Iic` for two unconditionally and norm-summable families
under a bounded module action, without assuming completeness of the module. -/
theorem _root_.HasSum.sum_smul_Iic_of_summable_norm {Γ : Type*} [AddCommSemigroup Γ]
    [PartialOrder Γ] [CanonicallyOrderedAdd Γ] [Sub Γ] [OrderedSub Γ] [AddLeftReflectLE Γ]
    [LocallyFiniteOrderBot Γ] {f : Γ → R} {g : Γ → M} {a : R} {b : M}
    (hf : HasSum f a) (hg : HasSum g b)
    (hf_norm : Summable fun k ↦ ‖f k‖) (hg_norm : Summable fun l ↦ ‖g l‖) :
    HasSum (fun n ↦ ∑ k ∈ Finset.Iic n, f k • g (n - k)) (a • b) :=
  (hf.smul_of_summable_norm hg hf_norm hg_norm).sum_Iic

/-- Scalar multiplication distributes over two infinite sums in an ultrametric normed module. -/
theorem _root_.HasSum.smul_of_nonarchimedean {α β : Type*} {f : α → R} {g : β → M} {a : R}
    {b : M} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun ij : α × β ↦ f ij.1 • g ij.2) (a • b) := by
  simpa only [AlgHom.toLinearMap_apply, Algebra.lsmul_apply] using
    hasSum_bilinear_of_nonarchimedean norm_lsmul_le hf hg

/-- The scalar multiple of two infinite sums in a Hausdorff ultrametric normed module is their
double sum. -/
protected theorem _root_.Summable.tsum_smul_tsum_of_nonarchimedean [T0Space M] {α β : Type*}
    {f : α → R} {g : β → M} (hf : Summable f) (hg : Summable g) :
    (∑' i, f i) • (∑' j, g j) = ∑' ij : α × β, f ij.1 • g ij.2 := by
  simpa only [AlgHom.toLinearMap_apply, Algebra.lsmul_apply] using
    bilinear_tsum_tsum_of_nonarchimedean norm_lsmul_le hf hg

section CauchyProduct

variable {A : Type*} [Add A] [Finset.HasAntidiagonal A]

/-- In an ultrametric normed module, the antidiagonal Cauchy product sums to the scalar multiple
of the original two sums. -/
theorem _root_.HasSum.sum_smul_antidiagonal_of_nonarchimedean {f : A → R} {g : A → M} {a : R}
    {b : M} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun n ↦ ∑ ij ∈ Finset.antidiagonal n, f ij.1 • g ij.2) (a • b) := by
  simpa only [AlgHom.toLinearMap_apply, Algebra.lsmul_apply] using
    hasSum_sum_bilinear_antidiagonal_of_nonarchimedean
      norm_lsmul_le hf hg

/-- The Cauchy-product formula for the scalar multiple of two infinite sums, grouped over the
antidiagonals of an additive index type, in a Hausdorff ultrametric normed module. -/
protected theorem _root_.Summable.tsum_smul_tsum_eq_tsum_sum_antidiagonal_of_nonarchimedean
    [T0Space M] {f : A → R} {g : A → M} (hf : Summable f) (hg : Summable g) :
    (∑' n, f n) • (∑' n, g n) =
      ∑' n, ∑ ij ∈ Finset.antidiagonal n, f ij.1 • g ij.2 := by
  simpa only [AlgHom.toLinearMap_apply, Algebra.lsmul_apply] using
    bilinear_tsum_tsum_eq_tsum_sum_antidiagonal_of_nonarchimedean
      norm_lsmul_le hf hg

end CauchyProduct

section Nat

/-- The natural-number Cauchy-product formula for the scalar multiple of two infinite sums, in a
Hausdorff ultrametric normed module. -/
protected theorem _root_.Summable.tsum_smul_tsum_eq_tsum_sum_range_of_nonarchimedean
    [T0Space M] {f : ℕ → R} {g : ℕ → M} (hf : Summable f) (hg : Summable g) :
    (∑' n, f n) • (∑' n, g n) =
      ∑' n, ∑ k ∈ Finset.range (n + 1), f k • g (n - k) := by
  simpa only [AlgHom.toLinearMap_apply, Algebra.lsmul_apply] using
    bilinear_tsum_tsum_eq_tsum_sum_range_of_nonarchimedean
      norm_lsmul_le hf hg

/-- In an ultrametric normed module, the natural-number Cauchy product sums to the scalar multiple
of the original two sums. -/
theorem _root_.HasSum.sum_smul_range_of_nonarchimedean {f : ℕ → R} {g : ℕ → M}
    {a : R} {b : M} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun n ↦ ∑ k ∈ Finset.range (n + 1), f k • g (n - k)) (a • b) := by
  simpa only [AlgHom.toLinearMap_apply, Algebra.lsmul_apply] using
    hasSum_sum_bilinear_range_of_nonarchimedean
      norm_lsmul_le hf hg

end Nat

end Module

section Laurent

/-! ### Bilateral Laurent series -/

/-- A Laurent series shifted by `k` places is multiplied by `uᵏ`. -/
theorem hasSum_laurent_shift {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalSemiring K]
    {f : ℤ → K} {u : K} (hu : u ≠ 0) {s : K} (k : ℤ) (hf : HasSum (fun n ↦ f n * u ^ n) s) :
    HasSum (fun n ↦ f (n - k) * u ^ n) (u ^ k * s) := by
  rw [← (Equiv.addRight k).hasSum_iff]
  convert hf.mul_left (u ^ k) using 1
  funext n
  simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right, zpow_add₀ hu]
  ring

/-- The Cauchy product of two absolutely convergent Laurent series over a complete normed
field. -/
theorem hasSum_laurent_mul_of_summable_norm {K : Type*} [NormedField K] [CompleteSpace K]
    {f g : ℤ → K} {u : K} (hu : u ≠ 0) (hf : Summable fun n ↦ ‖f n * u ^ n‖)
    (hg : Summable fun n ↦ ‖g n * u ^ n‖) :
    HasSum (fun n ↦ (∑' m, f m * g (n - m)) * u ^ n)
      ((∑' n, f n * u ^ n) * ∑' n, g n * u ^ n) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.2, p.1 - p.2)
      invFun := fun p ↦ (p.1 + p.2, p.1)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  have h := e.hasSum_iff.mpr
    ((Summable.of_norm hf).hasSum.mul (Summable.of_norm hg).hasSum
      (summable_mul_of_summable_norm hf hg))
  convert h.prod_fiberwise fun n ↦ (h.summable.prod_factor n).hasSum using 2 with n
  rw [← tsum_mul_right]
  congr 1 with m
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
  rw [show u ^ n = u ^ m * u ^ (n - m) by rw [← zpow_add₀ hu, add_sub_cancel]]
  ring

/-- Each coefficient `∑' m, f m * g (n - m)` of the Cauchy product of two absolutely summable
families over a complete normed ring is an unconditionally convergent sum. -/
theorem _root_.Summable.mul_sub_of_summable_norm {R : Type*} [NormedRing R] [CompleteSpace R]
    {f g : ℤ → R} (hf : Summable fun n ↦ ‖f n‖) (hg : Summable fun n ↦ ‖g n‖) (n : ℤ) :
    Summable fun m ↦ f m * g (n - m) :=
  Summable.of_norm_bounded (hf.mul_right (∑' k, ‖g k‖)) fun m ↦ (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (hg.le_tsum (n - m) fun _ _ ↦ norm_nonneg _) (norm_nonneg _))

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The Cauchy product of two convergent Laurent series. -/
theorem hasSum_laurent_mul {f g : ℤ → K} {u : K} (hu : u ≠ 0) {a b : K}
    (hf : HasSum (fun n ↦ f n * u ^ n) a) (hg : HasSum (fun n ↦ g n * u ^ n) b) :
    HasSum (fun n ↦ (∑' m, f m * g (n - m)) * u ^ n) (a * b) := by
  have h := hasSum_tsum_bilinear_sub_of_nonarchimedean (B := LinearMap.mul K K) (C := 1)
    (fun x y ↦ by simp [norm_mul]) hf hg
  simp only [LinearMap.mul_apply'] at h
  convert h using 2 with n
  rw [← tsum_mul_right]
  congr 1 with m
  rw [show u ^ n = u ^ m * u ^ (n - m) by rw [← zpow_add₀ hu, add_sub_cancel]]
  ring

/-- Each coefficient `∑' m, f m * g (n - m)` of the Cauchy product of two summable families is
an unconditionally convergent sum. -/
theorem _root_.Summable.mul_sub {f g : ℤ → K} (hf : Summable f) (hg : Summable g) (n : ℤ) :
    Summable (fun m ↦ f m * g (n - m)) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  simpa using hf.tendsto_cofinite_zero.mul
    (hg.tendsto_cofinite_zero.comp (Equiv.subLeft n).injective.tendsto_cofinite)

/-- The Cauchy product of two convergent bilateral series over a complete ultrametric normed
field: `∑ₙ ∑ₘ f(m) g(n - m) = (∑ f) (∑ g)`. -/
theorem _root_.HasSum.tsum_mul_sub {f g : ℤ → K} {a b : K} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun n ↦ ∑' m, f m * g (n - m)) (a * b) := by
  simpa using hasSum_laurent_mul (u := (1 : K)) one_ne_zero (by simpa using hf)
    (by simpa using hg)

/-- **The Leibniz rule for first moments.** The first moment `∑ n h(n)` of the Cauchy product
`h = f * g` is `f₁ g₀ + f₀ g₁`, where `f₀ = ∑ f(n)` and `f₁ = ∑ n f(n)`. -/
theorem _root_.HasSum.intCast_mul_tsum_mul_sub {f g : ℤ → K} {a a₁ b b₁ : K} (hf : HasSum f a)
    (hf₁ : HasSum (fun n : ℤ ↦ (n : K) * f n) a₁) (hg : HasSum g b)
    (hg₁ : HasSum (fun n : ℤ ↦ (n : K) * g n) b₁) :
    HasSum (fun n : ℤ ↦ (n : K) * ∑' m, f m * g (n - m)) (a₁ * b + a * b₁) := by
  refine ((hf₁.tsum_mul_sub hg).add (hf.tsum_mul_sub hg₁)).congr_fun fun n ↦ ?_
  rw [← (hf₁.summable.mul_sub hg.summable n).tsum_add
    (hf.summable.mul_sub hg₁.summable n), ← tsum_mul_left]
  congr 1 with m
  push_cast
  ring

/-- **The Leibniz rule for second moments.** With the weights `n (n - 1) / 2`, the second
moment of the Cauchy product `h = f * g` is `f₂ g₀ + f₁ g₁ + f₀ g₂`, where `f₀ = ∑ f(n)`,
`f₁ = ∑ n f(n)` and `f₂ = ∑ (n (n - 1) / 2) f(n)`. The halved weights are integers, so this
holds in every characteristic. -/
theorem _root_.HasSum.intCast_mul_sub_one_ediv_two_mul_tsum_mul_sub {f g : ℤ → K}
    {a a₁ a₂ b b₁ b₂ : K} (hf : HasSum f a) (hf₁ : HasSum (fun n : ℤ ↦ (n : K) * f n) a₁)
    (hf₂ : HasSum (fun n : ℤ ↦ ((n * (n - 1) / 2 : ℤ) : K) * f n) a₂) (hg : HasSum g b)
    (hg₁ : HasSum (fun n : ℤ ↦ (n : K) * g n) b₁)
    (hg₂ : HasSum (fun n : ℤ ↦ ((n * (n - 1) / 2 : ℤ) : K) * g n) b₂) :
    HasSum (fun n : ℤ ↦ ((n * (n - 1) / 2 : ℤ) : K) * ∑' m, f m * g (n - m))
      (a₂ * b + a₁ * b₁ + a * b₂) := by
  refine (((hf₂.tsum_mul_sub hg).add (hf₁.tsum_mul_sub hg₁)).add
    (hf.tsum_mul_sub hg₂)).congr_fun fun n ↦ ?_
  rw [← (hf₂.summable.mul_sub hg.summable n).tsum_add
    (hf₁.summable.mul_sub hg₁.summable n),
    ← (Summable.add (hf₂.summable.mul_sub hg.summable n)
      (hf₁.summable.mul_sub hg₁.summable n)).tsum_add
      (hf.summable.mul_sub hg₂.summable n), ← tsum_mul_left]
  congr 1 with m
  have h := Int.add_mul_add_sub_one_ediv_two m (n - m)
  rw [add_sub_cancel] at h
  rw [h]
  push_cast
  ring

end Laurent

/-- In a complete ultrametric normed group with a bounded scalar action, a cofinitely null family
scaled by multipliers of norm at most one is summable. -/
theorem summable_smul_of_tendsto_of_norm_le_one [SeminormedAddGroup R] [SMulZeroClass R M]
    [IsBoundedSMul R M] [CompleteSpace M] {ι : Type*} {f : ι → M}
    (hf : Tendsto f cofinite (𝓝 0)) {c : ι → R} (hc : ∀ i, ‖c i‖ ≤ 1) :
    Summable fun i ↦ c i • f i := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm (fun i ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hf))
  exact (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hc i))

/-- A family obtained from a summable one by multipliers of norm at most one is summable. -/
theorem summable_mul_of_norm_le_one {R ι : Type*} [SeminormedRing R] [IsUltrametricDist R]
    [CompleteSpace R] {f c : ι → R} (hf : Summable f) (hc : ∀ i, ‖c i‖ ≤ 1) :
    Summable (fun i ↦ c i * f i) := by
  simpa only [smul_eq_mul] using
    summable_smul_of_tendsto_of_norm_le_one hf.tendsto_cofinite_zero hc

/-- **Injectivity from a dominant coefficient.** Let `y` be a bounded function on `X` and let
`σ k : X → X` be maps with `σ k₀` surjective. If `∑ k, ‖c k‖` converges and is less than
`2 * ‖c k₀‖`, and the series `∑ k, c k • y (σ k x)` converges to `0` for every `x`, then `y = 0`.
For right translations `σ k x = x * h k` on a group, every `σ k` is surjective. -/
theorem _root_.Summable.eq_zero_of_hasSum_smul_comp_of_tsum_norm_lt {R F κ X : Type*}
    [SeminormedRing R] [NormedAddCommGroup F] [Module R F] [NormSMulClass R F] {c : κ → R}
    {σ : κ → X → X} {y : X → F} {C : ℝ} {k₀ : κ} (hc : Summable fun k ↦ ‖c k‖) (hy : ∀ x, ‖y x‖ ≤ C)
    (hσ : Function.Surjective (σ k₀)) (hc_lt : ∑' k, ‖c k‖ < 2 * ‖c k₀‖)
    (h_zero : ∀ x, HasSum (fun k ↦ c k • y (σ k x)) 0) : y = 0 := by
  classical
  have h_bdd : BddAbove (Set.range fun x ↦ ‖y x‖) := ⟨C, by rintro _ ⟨x, rfl⟩; exact hy x⟩
  set M : ℝ := ⨆ x, ‖y x‖
  have hM : 0 ≤ M := Real.iSup_nonneg fun x ↦ norm_nonneg (y x)
  -- Removing the term at `k₀` from the series at `x` bounds that term by the remaining ones.
  have h_le (x : X) : ‖c k₀‖ * ‖y (σ k₀ x)‖ ≤ (∑' k, ‖c k‖ - ‖c k₀‖) * M := by
    have h := ((h_zero x).sub (hasSum_ite_eq k₀ (c k₀ • y (σ k₀ x)))).norm_le_of_bounded
      ((hc.hasSum.sub (hasSum_ite_eq k₀ ‖c k₀‖)).mul_right M) fun k ↦ by
        by_cases hk : k = k₀
        · simp [hk]
        · simpa [hk, norm_smul] using
            mul_le_mul_of_nonneg_left (le_ciSup h_bdd (σ k x)) (norm_nonneg (c k))
    rwa [zero_sub, norm_neg, norm_smul] at h
  have hc_le : ‖c k₀‖ ≤ ∑' k, ‖c k‖ := hc.le_tsum k₀ fun _ _ ↦ norm_nonneg _
  -- Taking the supremum over `x` gives `‖c k₀‖ * M ≤ (∑' k, ‖c k‖ - ‖c k₀‖) * M`, so `M = 0`.
  have hM_le : ‖c k₀‖ * M ≤ (∑' k, ‖c k‖ - ‖c k₀‖) * M := by
    rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
    exact Real.iSup_le (hσ.forall.2 h_le) (mul_nonneg (sub_nonneg.2 hc_le) hM)
  have hM_zero : M = 0 := by nlinarith
  exact funext fun x ↦ norm_le_zero_iff.1 (hM_zero ▸ le_ciSup h_bdd x)

/-- **Comparison with a square-root weight.** In a real Banach space, if `∑_d ‖g(d)‖ / √d`
converges for a sequence `g`, then the series `∑_d g(d) / d` converges, because
`‖g(d)‖ / d ≤ ‖g(d)‖ / √d` for `d ≥ 1`. This is the convergence of the mean value in Wintner's
theorem. -/
theorem summable_inv_smul_of_summable_norm_div_sqrt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℕ → E}
    (hg : Summable fun d : ℕ ↦ ‖g d‖ / √d) : Summable fun d : ℕ ↦ (d : ℝ)⁻¹ • g d := by
  refine Summable.of_norm_bounded hg fun d ↦ ?_
  rcases d.eq_zero_or_pos with rfl | hd
  · simp
  have hd' : (1 : ℝ) ≤ d := mod_cast hd
  rw [norm_smul, norm_inv, Real.norm_natCast, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.sqrt_pos.2 (by linarith))
    ((Real.sqrt_le_left (by linarith)).2 (by nlinarith))

/-- If the real weights `w` are summable and `∑ ‖h‖² w` converges, then the family `w • h` is
summable. -/
theorem _root_.Summable.smul_of_summable_norm_sq_mul {ι E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {w : ι → ℝ} {h : ι → E} (hw : Summable w)
    (hwh : Summable fun j ↦ ‖h j‖ ^ 2 * w j) :
    Summable fun j ↦ w j • h j := by
  refine Summable.of_norm_bounded (hwh.abs.add hw.abs) fun j ↦ ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
  have h1 : ‖h j‖ ≤ ‖h j‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖h j‖ - 1)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (w j))]

end TauCeti

section OperatorCauchyProduct

open scoped BigOperators

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The antidiagonal Cauchy product of a norm-summable family of continuous linear maps and a
norm-summable family of vectors sums to the limit operator applied to the limit vector. Neither
space needs to be complete. -/
theorem HasSum.sum_clm_apply_antidiagonal_of_summable_norm
    {A : Type*} [Add A] [Finset.HasAntidiagonal A]
    {f : A → E →L[𝕜] F} {g : A → E} {T : E →L[𝕜] F} {v : E}
    (hf : HasSum f T) (hg : HasSum g v)
    (hfn : Summable fun n ↦ ‖f n‖) (hgn : Summable fun n ↦ ‖g n‖) :
    HasSum (fun n ↦ ∑ kl ∈ Finset.antidiagonal n, f kl.1 (g kl.2)) (T v) := by
  have h := TauCeti.hasSum_sum_bilinear_antidiagonal_of_summable_norm
    (R := 𝕜) (B := ContinuousLinearMap.coeLM 𝕜) (C := 1)
    (fun S x ↦ by
      simpa only [ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe, one_mul] using
        S.le_opNorm x)
    hf hg hfn hgn
  simpa only [ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe] using h

/-- The `Finset.range (n + 1)` Cauchy product `∑_{k=0}^n f_k(g_{n-k})` of a norm-summable sequence
of continuous linear maps and a norm-summable sequence of vectors sums to `T v`. Neither space
needs to be complete. -/
theorem HasSum.sum_clm_apply_range_of_summable_norm
    {f : ℕ → E →L[𝕜] F} {g : ℕ → E} {T : E →L[𝕜] F} {v : E}
    (hf : HasSum f T) (hg : HasSum g v)
    (hfn : Summable fun n ↦ ‖f n‖) (hgn : Summable fun n ↦ ‖g n‖) :
    HasSum (fun n ↦ ∑ k ∈ Finset.range (n + 1), f k (g (n - k))) (T v) := by
  have h := TauCeti.hasSum_sum_bilinear_range_of_summable_norm
    (R := 𝕜) (B := ContinuousLinearMap.coeLM 𝕜) (C := 1)
    (fun S x ↦ by
      simpa only [ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe, one_mul] using
        S.le_opNorm x)
    hf hg hfn hgn
  simpa only [ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe] using h

end OperatorCauchyProduct

end
