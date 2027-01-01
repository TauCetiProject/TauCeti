/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary

/-!
# Hilbert direct sums of Hilbert C⋆-modules

For a family `E : ι → Type*` of Hilbert C⋆-modules over a C⋆-algebra `A`, indexed by an
arbitrary type `ι`, the Hilbert direct sum `TauCeti.hilbertSum A E` consists of the families
`x` with `x i ∈ E i` for which the net of finite sums `∑ i ∈ s, ⟪x i, x i⟫_A` converges in the
norm of `A`. Its inner product is `⟪x, y⟫_A = ∑' i, ⟪x i, y i⟫_A`.

This is *not* the space of families with `∑ i, ‖x i‖ ^ 2 < ∞`: summability is asked of the
`A`-valued inner products themselves, and over an infinite-dimensional `A`, such as the compact
operators, it is in general a strictly weaker condition. The standard module `ℓ²(ℕ, A)` of a
C⋆-algebra, the setting of Kasparov's stabilization theorem, is the Hilbert direct sum of
countably many copies of `A`.

Summability of `⟪x i, y i⟫_A` for two such families, and so the vector-space structure, comes from
the Cauchy–Schwarz inequality in the finite sums `C⋆ᵐᵒᵈ(A, Π i : s, E i)`; completeness from the
same finite sums, through which a coordinatewise limit is controlled uniformly.

The Hilbert direct sum is a submodule of the type synonym `TauCeti.HilbertSumCarrier E` of
`Π i, E i`, which carries no topology; the norm, the uniformity and the bornology are those of the
C⋆-module norm `‖x‖ = √‖∑' i, ⟪x i, x i⟫_A‖`.

## Main declarations

* `TauCeti.hilbertSum A E`: the Hilbert direct sum, with `TauCeti.mem_hilbertSum_iff`.
* `CStarModule.norm_sum_inner_sq_le`: the Cauchy–Schwarz inequality for finite sums of inner
  products, and `CStarModule.summable_inner_of_summable_inner_self`: if the inner squares of two
  families are summable, so are their inner products. For one of the families it is enough that
  the finite partial sums of the inner squares are bounded
  (`CStarModule.summable_inner_of_forall_norm_sum_le`).
* `TauCeti.hilbertSum.instCStarModule`, with `TauCeti.hilbertSum.inner_def` and
  `TauCeti.hilbertSum.hasSum_inner`: the Hilbert direct sum is a C⋆-module over `A`.
* `TauCeti.hilbertSum.instCompleteSpace`: the Hilbert direct sum of complete modules is
  complete.
* `TauCeti.hilbertSum.single A E i`: the inclusion of the `i`-th summand, as an adjointable map
  whose adjoint is the coordinate projection `x ↦ x i` (`TauCeti.hilbertSum.adjoint_single_apply`).
  The inclusions are isometries with mutually orthogonal ranges.
* `TauCeti.hilbertSum.inner_sub_sum_single_self`: the inner square of `x` minus a finite
  truncation.
* `TauCeti.hilbertSum.hasSum_single`: every `x` is the sum `∑ i, single i (x i)`, and therefore
  the finitely supported families are dense (`TauCeti.hilbertSum.dense_setOf_finite_support`) and
  a closed subspace containing every summand is everything
  (`TauCeti.hilbertSum.eq_top_of_isClosed_of_single_mem`).
* `TauCeti.hilbertSum.adjointableMap_ext`: an adjointable map out of the Hilbert direct sum is
  determined by its restrictions to the summands.
* `TauCeti.hilbertSum.piUnitary`: over a finite index set, the Hilbert direct sum is unitarily
  isomorphic to Mathlib's finite direct sum `C⋆ᵐᵒᵈ(A, Π i, E i)`.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1.
-/

public section

open CStarModule WithCStarModule Filter Topology
open scoped InnerProductSpace

section Restrict

variable {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)]

/-- The restriction of a family to a finite set of indices, as an element of the finite direct
sum `C⋆ᵐᵒᵈ(A, Π i : s, E i)`. -/
private def restrict (A : Type*) (s : Finset ι) (x : ∀ i, E i) : C⋆ᵐᵒᵈ(A, Π i : s, E i) :=
  (WithCStarModule.equiv A (Π i : s, E i)).symm fun i ↦ x i

private theorem restrict_sub (A : Type*) (s : Finset ι) (x y : ∀ i, E i) :
    restrict A s (x - y) = restrict A s x - restrict A s y := rfl

omit [∀ i, AddCommGroup (E i)] in
private theorem continuous_restrict [∀ i, UniformSpace (E i)] (A : Type*) (s : Finset ι) :
    Continuous (restrict A s : (∀ i, E i) → C⋆ᵐᵒᵈ(A, Π i : s, E i)) :=
  (uniformEquiv (A := A)).symm.continuous.comp (continuous_pi fun _ ↦ continuous_apply _)

end Restrict

section FiniteSums

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  [∀ i, SMul A (E i)] [∀ i, CStarModule A (E i)]

private theorem inner_restrict (s : Finset ι) (x y : ∀ i, E i) :
    ⟪restrict A s x, restrict A s y⟫_A = ∑ i ∈ s, ⟪x i, y i⟫_A := by
  rw [pi_inner]
  exact Finset.sum_coe_sort s fun i ↦ ⟪x i, y i⟫_A

omit [StarOrderedRing A] in
private theorem norm_restrict_sq (s : Finset ι) (x : ∀ i, E i) :
    ‖restrict A s x‖ ^ 2 = ‖∑ i ∈ s, ⟪x i, x i⟫_A‖ := by
  rw [pi_norm_sq]
  exact congrArg norm (Finset.sum_coe_sort s fun i ↦ ⟪x i, x i⟫_A)

/-- **Cauchy–Schwarz for finite sums of inner products.** For families `x` and `y` of vectors in
C⋆-modules `E i` and a finite set `s` of indices,
`‖∑ i ∈ s, ⟪x i, y i⟫‖ ^ 2 ≤ ‖∑ i ∈ s, ⟪x i, x i⟫‖ * ‖∑ i ∈ s, ⟪y i, y i⟫‖`. -/
theorem CStarModule.norm_sum_inner_sq_le (s : Finset ι) (x y : ∀ i, E i) :
    ‖∑ i ∈ s, ⟪x i, y i⟫_A‖ ^ 2 ≤ ‖∑ i ∈ s, ⟪x i, x i⟫_A‖ * ‖∑ i ∈ s, ⟪y i, y i⟫_A‖ := by
  let _ : NormedAddCommGroup C⋆ᵐᵒᵈ(A, Π i : s, E i) := CStarModule.normedAddCommGroup A
  rw [← inner_restrict, ← norm_restrict_sq, ← norm_restrict_sq, ← mul_pow]
  gcongr
  exact norm_inner_le C⋆ᵐᵒᵈ(A, Π i : s, E i)

/-- If the finite partial sums of `∑ i, ⟪x i, x i⟫` are bounded in norm and the inner squares of `y`
are summable, then the inner products `⟪x i, y i⟫` are summable. -/
theorem CStarModule.summable_inner_of_forall_norm_sum_le {x y : ∀ i, E i} {C : ℝ}
    (hx : ∀ s : Finset ι, ‖∑ i ∈ s, ⟪x i, x i⟫_A‖ ≤ C) (hy : Summable fun i ↦ ⟪y i, y i⟫_A) :
    Summable fun i ↦ ⟪x i, y i⟫_A := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hx ∅)
  rw [summable_iff_vanishing_norm] at hy ⊢
  intro ε hε
  obtain ⟨s, hs⟩ := hy (ε ^ 2 / (C + 1)) (by positivity)
  refine ⟨s, fun t ht ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  calc ‖∑ i ∈ t, ⟪x i, y i⟫_A‖ ^ 2
      ≤ ‖∑ i ∈ t, ⟪x i, x i⟫_A‖ * ‖∑ i ∈ t, ⟪y i, y i⟫_A‖ := norm_sum_inner_sq_le t x y
    _ ≤ (C + 1) * ‖∑ i ∈ t, ⟪y i, y i⟫_A‖ := by gcongr; linarith [hx t]
    _ < ε ^ 2 := (lt_div_iff₀' (by positivity)).mp (hs t ht)

/-- If the inner squares of two families are summable, so are their inner products. -/
theorem CStarModule.summable_inner_of_summable_inner_self {x y : ∀ i, E i}
    (hx : Summable fun i ↦ ⟪x i, x i⟫_A) (hy : Summable fun i ↦ ⟪y i, y i⟫_A) :
    Summable fun i ↦ ⟪x i, y i⟫_A :=
  summable_inner_of_forall_norm_sum_le (fun s ↦ CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (hx.sum_le_tsum s fun _ _ ↦ inner_self_nonneg)
    (Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg)) hy

end FiniteSums

namespace TauCeti

section Carrier

variable {ι : Type*} (E : ι → Type*) [∀ i, AddCommGroup (E i)]

/-- The type synonym of `Π i, E i` that the Hilbert direct sum is a submodule of. It carries the
algebraic structure of the product but no topology, so that the Hilbert direct sum does not
inherit the product topology. -/
@[expose] def HilbertSumCarrier : Type _ := ∀ i, E i

instance : AddCommGroup (HilbertSumCarrier E) := inferInstanceAs (AddCommGroup (∀ i, E i))

instance [∀ i, Module ℂ (E i)] : Module ℂ (HilbertSumCarrier E) :=
  inferInstanceAs (Module ℂ (∀ i, E i))

end Carrier

section Module

variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {ι : Type*} (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  [∀ i, SMul A (E i)] [∀ i, CStarModule A (E i)]

/-- The **Hilbert direct sum** of a family `E` of Hilbert C⋆-modules over `A`: the families `x`
with `x i ∈ E i` for which `∑ i, ⟪x i, x i⟫_A` is summable in `A`. It is a submodule of the
type synonym `HilbertSumCarrier E` of `Π i, E i`, so that it does not inherit the product
topology. -/
noncomputable def hilbertSum : Submodule ℂ (HilbertSumCarrier E) where
  carrier := {x | Summable fun i ↦ ⟪(x : ∀ i, E i) i, (x : ∀ i, E i) i⟫_A}
  add_mem' {x y} hx hy := by
    have hxy := summable_inner_of_summable_inner_self hx hy
    have hyx := summable_inner_of_summable_inner_self hy hx
    have h (i : ι) : ((x + y : HilbertSumCarrier E) : ∀ i, E i) i =
        (x : ∀ i, E i) i + (y : ∀ i, E i) i := rfl
    simpa [h, add_add_add_comm] using (hx.add hxy).add (hyx.add hy)
  zero_mem' := by
    have h (i : ι) : ((0 : HilbertSumCarrier E) : ∀ i, E i) i = 0 := rfl
    simp [h]
  smul_mem' c x hx := by
    have h (i : ι) : ((c • x : HilbertSumCarrier E) : ∀ i, E i) i = c • (x : ∀ i, E i) i := rfl
    simpa [h, inner_smul_left_complex, smul_smul] using hx.const_smul (c * starRingEnd ℂ c)

variable {A E}

/-- A family lies in the Hilbert direct sum exactly when its inner squares are summable. -/
theorem mem_hilbertSum_iff {x : HilbertSumCarrier E} :
    x ∈ hilbertSum A E ↔ Summable fun i ↦ ⟪(x : ∀ i, E i) i, (x : ∀ i, E i) i⟫_A :=
  Iff.rfl

namespace hilbertSum

/-- An element of the Hilbert direct sum is a family `x` with `x i ∈ E i`. -/
instance instDFunLike : DFunLike (hilbertSum A E) ι E where
  coe x := (x : HilbertSumCarrier E)
  coe_injective _ _ h := Subtype.ext h

@[ext]
theorem ext {x y : hilbertSum A E} (h : ∀ i, x i = y i) : x = y :=
  DFunLike.ext _ _ h

@[simp] theorem mk_apply (x : ∀ i, E i) (hx : (x : HilbertSumCarrier E) ∈ hilbertSum A E) (i : ι) :
    (⟨x, hx⟩ : hilbertSum A E) i = x i := rfl

/-- The inner squares of an element of the Hilbert direct sum are summable. -/
theorem summable_inner_self (x : hilbertSum A E) : Summable fun i ↦ ⟪x i, x i⟫_A :=
  x.property

/-- The inner products of two elements of the Hilbert direct sum are summable. -/
theorem summable_inner (x y : hilbertSum A E) : Summable fun i ↦ ⟪x i, y i⟫_A :=
  summable_inner_of_summable_inner_self x.property y.property

@[simp] theorem zero_apply (i : ι) : (0 : hilbertSum A E) i = 0 := rfl

@[simp] theorem add_apply (x y : hilbertSum A E) (i : ι) : (x + y) i = x i + y i := rfl

@[simp] theorem neg_apply (x : hilbertSum A E) (i : ι) : (-x) i = -x i := rfl

@[simp] theorem sub_apply (x y : hilbertSum A E) (i : ι) : (x - y) i = x i - y i := rfl

@[simp] theorem sum_apply {κ : Type*} (s : Finset κ) (f : κ → hilbertSum A E) (i : ι) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => simp [Finset.sum_insert hk, ih]

@[simp] theorem smul_apply (c : ℂ) (x : hilbertSum A E) (i : ι) : (c • x) i = c • x i := rfl

variable (A E) in
theorem coe_zero : ⇑(0 : hilbertSum A E) = 0 := rfl

theorem coe_add (x y : hilbertSum A E) : ⇑(x + y) = ⇑x + ⇑y := rfl

theorem coe_neg (x : hilbertSum A E) : ⇑(-x) = -⇑x := rfl

theorem coe_sub (x y : hilbertSum A E) : ⇑(x - y) = ⇑x - ⇑y := rfl

theorem coe_smul (c : ℂ) (x : hilbertSum A E) : ⇑(c • x) = c • ⇑x := rfl

/-- The Hilbert direct sum is closed under the coordinatewise action of `A`. -/
theorem coeff_smul_mem (a : A) {x : HilbertSumCarrier E} (hx : x ∈ hilbertSum A E) :
    ((fun i ↦ a • (x : ∀ i, E i) i : ∀ i, E i) : HilbertSumCarrier E) ∈ hilbertSum A E := by
  refine mem_hilbertSum_iff.mpr ?_
  simpa [CStarModule.inner_smul_left, mul_assoc] using (hx.mul_left a).mul_right (star a)

/-- The coefficient algebra acts on the Hilbert direct sum coordinatewise. -/
noncomputable instance : SMul A (hilbertSum A E) where
  smul a x := ⟨_, coeff_smul_mem a x.property⟩

@[simp] theorem coeff_smul_apply (a : A) (x : hilbertSum A E) (i : ι) :
    (a • x) i = a • x i := rfl

theorem coe_coeff_smul (a : A) (x : hilbertSum A E) : ⇑(a • x) = a • ⇑x := rfl

/-- The norm of the Hilbert direct sum, `‖x‖ = √‖∑' i, ⟪x i, x i⟫_A‖`. -/
noncomputable instance : Norm (hilbertSum A E) where
  norm x := √‖∑' i, ⟪x i, x i⟫_A‖

theorem norm_def (x : hilbertSum A E) : ‖x‖ = √‖∑' i, ⟪x i, x i⟫_A‖ := rfl

/-- The Hilbert direct sum is a C⋆-module, with `⟪x, y⟫_A = ∑' i, ⟪x i, y i⟫_A`. -/
noncomputable instance instCStarModule : CStarModule A (hilbertSum A E) where
  inner x y := ∑' i, ⟪x i, y i⟫_A
  inner_add_right {x y z} := by
    simpa using (summable_inner x y).tsum_add (summable_inner x z)
  inner_self_nonneg := tsum_nonneg fun _ ↦ inner_self_nonneg
  inner_self {x} := by
    refine ⟨fun h ↦ ext fun i ↦ (inner_self (A := A)).mp (le_antisymm ?_ inner_self_nonneg),
      fun h ↦ by simp [h]⟩
    simpa [h] using (summable_inner_self x).le_tsum i fun j _ ↦ inner_self_nonneg (A := A)
  inner_smul_right {a x y} := by
    simpa using (summable_inner x y).tsum_mul_left a
  inner_smul_right_complex {c x y} := by
    simpa using (summable_inner x y).tsum_const_smul c
  star_inner x y := by simpa using tsum_star (f := fun i ↦ ⟪x i, y i⟫_A)
  norm_eq_sqrt_norm_inner_self _ := rfl

/-- The inner product of the Hilbert direct sum is the sum of the coordinatewise inner products. -/
theorem inner_def (x y : hilbertSum A E) : ⟪x, y⟫_A = ∑' i, ⟪x i, y i⟫_A := rfl

/-- The coordinatewise inner products sum, unconditionally in the norm of `A`, to `⟪x, y⟫_A`. -/
theorem hasSum_inner (x y : hilbertSum A E) : HasSum (fun i ↦ ⟪x i, y i⟫_A) ⟪x, y⟫_A :=
  (summable_inner x y).hasSum

noncomputable instance : NormedAddCommGroup (hilbertSum A E) :=
  .ofCore (normedSpaceCore A)

noncomputable instance : NormedSpace ℂ (hilbertSum A E) :=
  .ofCore (normedSpaceCore A)

/-- A finite partial sum of the inner squares is bounded in norm by the square of the norm. -/
theorem norm_sum_inner_self_le (x : hilbertSum A E) (s : Finset ι) :
    ‖∑ i ∈ s, ⟪x i, x i⟫_A‖ ≤ ‖x‖ ^ 2 := by
  rw [norm_sq_eq A, inner_def]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (sum_le_hasSum s (fun _ _ ↦ inner_self_nonneg) (hasSum_inner x x))
    (Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg)

/-- Each coordinate of an element of the Hilbert direct sum is bounded by its norm. -/
theorem norm_apply_le (x : hilbertSum A E) (i : ι) : ‖x i‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  simpa [norm_sq_eq A] using norm_sum_inner_self_le x {i}

/-- If every finite partial sum of the inner squares of `x` has norm at most `C`, then
`‖x‖ ^ 2 ≤ C`. -/
theorem norm_sq_le_of_forall_sum_le (x : hilbertSum A E) {C : ℝ}
    (h : ∀ s : Finset ι, ‖∑ i ∈ s, ⟪x i, x i⟫_A‖ ≤ C) : ‖x‖ ^ 2 ≤ C := by
  rw [norm_sq_eq A]
  exact le_of_tendsto' (hasSum_inner x x).norm h

/-- The coordinate map into the product, which carries the product uniformity, is uniformly
continuous. -/
theorem uniformContinuous_coe : UniformContinuous (⇑· : hilbertSum A E → ∀ i, E i) := by
  refine uniformContinuous_pi.mpr fun i ↦ ?_
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).uniformContinuous
  simpa [dist_eq_norm] using norm_apply_le (x - y) i

/-- The coordinate map into the product, which carries the product topology, is continuous. -/
theorem continuous_coe : Continuous (⇑· : hilbertSum A E → ∀ i, E i) :=
  uniformContinuous_coe.continuous

section Complete

private theorem norm_restrict_coe_le (x : hilbertSum A E) (s : Finset ι) :
    ‖restrict A s (⇑x)‖ ≤ ‖x‖ :=
  le_of_sq_le_sq ((norm_restrict_sq s _).trans_le (norm_sum_inner_self_le x s)) (norm_nonneg x)

/-- A family that is approximated, uniformly in every finite-sum norm, by members of the Hilbert
direct sum lies in the Hilbert direct sum. -/
private theorem summable_inner_self_of_approx (g : ∀ i, E i)
    (h : ∀ ε > 0, ∃ x : hilbertSum A E, ∀ s : Finset ι, ‖restrict A s (⇑x - g)‖ ≤ ε) :
    Summable fun i ↦ ⟪g i, g i⟫_A := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  set δ := √ε / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨x, hx⟩ := h δ hδ
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (summable_inner_self x) (δ ^ 2) (by positivity)
  refine ⟨s, fun t ht ↦ ?_⟩
  have hxt : ‖restrict A t (⇑x)‖ < δ :=
    lt_of_pow_lt_pow_left₀ 2 hδ.le ((norm_restrict_sq t _).trans_lt (hs t ht))
  have hgt : ‖restrict A t g‖ < √ε := by
    calc ‖restrict A t g‖ = ‖restrict A t (⇑x) - restrict A t (⇑x - g)‖ := by
          rw [restrict_sub, sub_sub_cancel]
      _ ≤ ‖restrict A t (⇑x)‖ + ‖restrict A t (⇑x - g)‖ := norm_sub_le _ _
      _ < δ + δ := add_lt_add_of_lt_of_le hxt (hx t)
      _ = √ε := add_halves _
  rw [← norm_restrict_sq, ← Real.sq_sqrt hε.le]
  exact pow_lt_pow_left₀ hgt (norm_nonneg _) two_ne_zero

/-- The Hilbert direct sum of complete C⋆-modules is complete. -/
instance instCompleteSpace [∀ i, CompleteSpace (E i)] : CompleteSpace (hilbertSum A E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  -- The coordinates converge, to a family `g` in the product.
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (uniformContinuous_coe.comp_cauchySeq hf)
  -- In each finite-sum norm, `f n - g` is the limit of `f n - f m` as `m → ∞`.
  have key : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ s : Finset ι, ‖restrict A s (⇑(f n) - g)‖ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf ε hε
    refine ⟨N, fun n hn s ↦ ?_⟩
    have hlim : Tendsto (fun m ↦ restrict A s (⇑(f n) - ⇑(f m))) atTop
        (𝓝 (restrict A s (⇑(f n) - g))) :=
      ((continuous_restrict A s).tendsto _).comp (tendsto_const_nhds.sub hg)
    refine le_of_tendsto hlim.norm (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    rw [← coe_sub]
    refine (norm_restrict_coe_le _ s).trans ?_
    rw [← dist_eq_norm, dist_comm]
    exact (hN m hm n hn).le
  have hgmem : (g : HilbertSumCarrier E) ∈ hilbertSum A E :=
    summable_inner_self_of_approx g fun ε hε ↦ (key ε hε).elim fun N hN ↦ ⟨f N, hN N le_rfl⟩
  refine ⟨⟨g, hgmem⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := key (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  rw [dist_eq_norm]
  refine (norm_sq_le_of_forall_sum_le _ fun s ↦ ?_).trans_lt
    (pow_lt_pow_left₀ (half_lt_self hε) (by positivity) two_ne_zero)
  calc ‖∑ i ∈ s, ⟪(f n - ⟨g, hgmem⟩) i, (f n - ⟨g, hgmem⟩) i⟫_A‖
      = ‖restrict A s (⇑(f n) - g)‖ ^ 2 := (norm_restrict_sq s _).symm
    _ ≤ (ε / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hN n hn s) 2

end Complete

end hilbertSum

end Module

section Adjointable

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
  [∀ i, SMul A (E i)] [∀ i, CStarModule A (E i)]

namespace hilbertSum

section Single

variable [DecidableEq ι]

/-- A family with a single nonzero coordinate lies in the Hilbert direct sum. -/
theorem single_mem (i : ι) (x : E i) :
    (Pi.single i x : HilbertSumCarrier E) ∈ hilbertSum A E := by
  refine mem_hilbertSum_iff.mpr (summable_of_ne_finset_zero (s := {i}) fun j hj ↦ ?_)
  simp [Pi.single_eq_of_ne (Finset.notMem_singleton.mp hj)]

omit [StarOrderedRing A] in
private theorem tsum_inner_single_left (i : ι) (x : E i) (y : ∀ j, E j) :
    ∑' j, ⟪(Pi.single i x : ∀ j, E j) j, y j⟫_A = ⟪x, y i⟫_A := by
  rw [tsum_eq_single i fun j hj ↦ by simp [Pi.single_eq_of_ne hj]]
  simp

variable (A E) in
/-- The inclusion `x ↦ Pi.single i x` of the `i`-th summand into the Hilbert direct sum, as an
adjointable map. Its adjoint is the `i`-th coordinate projection
(`TauCeti.hilbertSum.adjoint_single_apply`). -/
noncomputable def single (i : ι) : AdjointableMap A (E i) (hilbertSum A E) where
  toContinuousLinearMap := LinearMap.mkContinuous
    { toFun x := ⟨Pi.single i x, single_mem i x⟩
      map_add' x y := Subtype.ext (Pi.single_add i x y)
      map_smul' c x := Subtype.ext (Pi.single_smul i c x) } 1 fun x ↦ by
    have h := tsum_inner_single_left (A := A) i x (Pi.single i x)
    rw [Pi.single_eq_same] at h
    simp [norm_def, h, norm_eq_sqrt_norm_inner_self (A := A) (x := x)]
  adjoint' := LinearMap.mkContinuous
    { toFun y := y i
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } 1 fun y ↦ (norm_apply_le y i).trans_eq (one_mul _).symm
  inner_map_eq' x y := tsum_inner_single_left i x y

@[simp] theorem single_apply_apply (i j : ι) (x : E i) :
    single A E i x j = (Pi.single i x : ∀ j, E j) j := (rfl)

theorem single_apply_self (i : ι) (x : E i) : single A E i x i = x := by simp

theorem single_apply_ne {i j : ι} (h : j ≠ i) (x : E i) : single A E i x j = 0 := by
  simp [Pi.single_eq_of_ne h]

/-- The adjoint of the inclusion of the `i`-th summand is the `i`-th coordinate projection. -/
@[simp] theorem adjoint_single_apply (i : ι) (y : hilbertSum A E) :
    (single A E i).adjoint y = y i :=
  AdjointableMap.adjoint_mk_apply ..

/-- The inclusion of the `i`-th summand is adjoint to the `i`-th coordinate:
`⟪single i x, y⟫_A = ⟪x, y i⟫_A`. -/
@[simp] theorem inner_single_left (i : ι) (x : E i) (y : hilbertSum A E) :
    ⟪single A E i x, y⟫_A = ⟪x, y i⟫_A :=
  tsum_inner_single_left i x y

/-- The inclusion of the `i`-th summand is adjoint to the `i`-th coordinate:
`⟪x, single i y⟫_A = ⟪x i, y⟫_A`. -/
@[simp] theorem inner_single_right (i : ι) (x : hilbertSum A E) (y : E i) :
    ⟪x, single A E i y⟫_A = ⟪x i, y⟫_A := by
  rw [← star_inner (A := A) (single A E i y) x, inner_single_left, star_inner]

/-- The inclusion of a summand is an isometry: its adjoint is a left inverse. -/
@[simp] theorem adjoint_single_comp_single (i : ι) :
    (single A E i).adjoint.comp (single A E i) = AdjointableMap.id A (E i) := by
  ext x
  simp

/-- The inclusions of distinct summands have orthogonal ranges. -/
theorem adjoint_single_comp_single_of_ne {i j : ι} (h : i ≠ j) :
    (single A E j).adjoint.comp (single A E i) = 0 := by
  ext x
  simp [Pi.single_eq_of_ne h.symm]

/-- The inclusion of a summand preserves norms. -/
@[simp] theorem norm_single (i : ι) (x : E i) : ‖single A E i x‖ = ‖x‖ :=
  AdjointableMap.norm_map_of_adjoint_comp_self_eq_id (adjoint_single_comp_single i) x

/-- The inclusion of a summand is a metric isometry. -/
theorem isometry_single (i : ι) : Isometry (single A E i) :=
  AdjointableMap.isometry_of_adjoint_comp_self_eq_id (adjoint_single_comp_single i)

/-- The inner square of `x` minus its truncation to a finite set `s` of coordinates is
`⟪x, x⟫ - ∑ i ∈ s, ⟪x i, x i⟫`. -/
theorem inner_sub_sum_single_self (x : hilbertSum A E) (s : Finset ι) :
    ⟪x - ∑ i ∈ s, single A E i (x i), x - ∑ i ∈ s, single A E i (x i)⟫_A =
      ⟪x, x⟫_A - ∑ i ∈ s, ⟪x i, x i⟫_A := by
  refine HasSum.unique (hasSum_inner _ _) ?_
  have hs : HasSum (fun j ↦ if j ∈ s then ⟪x j, x j⟫_A else 0) (∑ i ∈ s, ⟪x i, x i⟫_A) := by
    simpa using hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ι)
      (f := fun j ↦ if j ∈ s then ⟪x j, x j⟫_A else 0) (s := s) fun j hj ↦ by simp [hj]
  convert (hasSum_inner x x).sub hs using 1
  funext j
  by_cases hj : j ∈ s <;> simp [hj]

/-- Every element of the Hilbert direct sum is the sum of its coordinates, included through the
summands. Density of the finitely supported families follows: see
`TauCeti.hilbertSum.dense_setOf_finite_support`. -/
theorem hasSum_single (x : hilbertSum A E) : HasSum (fun i ↦ single A E i (x i)) x := by
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have key (s : Finset ι) : ‖∑ i ∈ s, single A E i (x i) - x‖ =
      √‖⟪x, x⟫_A - ∑ i ∈ s, ⟪x i, x i⟫_A‖ := by
    rw [norm_sub_rev, norm_eq_sqrt_norm_inner_self (A := A), inner_sub_sum_single_self]
  simp_rw [key]
  simpa using ((tendsto_const_nhds (x := ⟪x, x⟫_A)).sub (hasSum_inner x x)).norm.sqrt

/-- A norm-closed subspace of the Hilbert direct sum that contains the image of every summand is
the whole module. -/
theorem eq_top_of_isClosed_of_single_mem {N : Submodule ℂ (hilbertSum A E)}
    (hN : IsClosed (N : Set (hilbertSum A E))) (h : ∀ i x, single A E i x ∈ N) :
    N = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ hN.mem_of_tendsto (hasSum_single x)
    (Eventually.of_forall fun _ ↦ N.sum_mem fun i _ ↦ h i (x i))

/-- Adjointable maps out of the Hilbert direct sum that agree on every summand are equal. -/
@[ext]
theorem adjointableMap_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F]
    [CStarModule A F] {S S' : AdjointableMap A (hilbertSum A E) F}
    (h : ∀ i, S.comp (single A E i) = S'.comp (single A E i)) : S = S' :=
  AdjointableMap.ext fun x ↦ ((hasSum_single x).map S S.continuous).unique <| by
    convert (hasSum_single x).map S' S'.continuous using 1
    funext i
    simpa using DFunLike.congr_fun (h i) (x i)

end Single

/-- The finitely supported families are dense in the Hilbert direct sum. -/
theorem dense_setOf_finite_support : Dense {x : hilbertSum A E | {i | x i ≠ 0}.Finite} := by
  classical
  refine fun x ↦ mem_closure_of_tendsto (hasSum_single x) (Eventually.of_forall fun s ↦ ?_)
  refine s.finite_toSet.subset fun j hj ↦ Finset.mem_coe.mpr ?_
  by_contra h
  simp [h] at hj

section Finite

variable [Fintype ι]

omit [Fintype ι] in
private theorem surjective_equiv_symm_coe [Finite ι] :
    Function.Surjective fun x : hilbertSum A E ↦ (WithCStarModule.equiv A (Π i, E i)).symm ⇑x :=
  fun z ↦ ⟨⟨WithCStarModule.equiv A _ z, .of_finite⟩, rfl⟩

private theorem inner_equiv_symm_coe (x y : hilbertSum A E) :
    ⟪(WithCStarModule.equiv A (Π i, E i)).symm ⇑x, (WithCStarModule.equiv A (Π i, E i)).symm ⇑y⟫_A =
      ⟪x, y⟫_A := by
  simp [pi_inner, inner_def, tsum_fintype]

variable (A E) in
/-- Over a finite index set, the Hilbert direct sum is unitarily isomorphic to the finite direct
sum `C⋆ᵐᵒᵈ(A, Π i, E i)`, compatibly with the coordinates (`TauCeti.hilbertSum.piUnitary_apply`).
-/
noncomputable def piUnitary : CStarModuleUnitary A (hilbertSum A E) C⋆ᵐᵒᵈ(A, Π i, E i) :=
  .ofSurjective _ surjective_equiv_symm_coe inner_equiv_symm_coe

/-- The unitary onto the finite direct sum preserves every coordinate. -/
@[simp] theorem piUnitary_apply (x : hilbertSum A E) (i : ι) : piUnitary A E x i = x i := by
  rw [piUnitary, CStarModuleUnitary.ofSurjective_apply, equiv_symm_pi_apply]

/-- The inverse of the unitary onto the finite direct sum preserves every coordinate. -/
@[simp] theorem piUnitary_symm_apply (z : C⋆ᵐᵒᵈ(A, Π i, E i)) (i : ι) :
    (piUnitary A E).symm z i = z i := by
  rw [← piUnitary_apply, CStarModuleUnitary.apply_symm_apply]

end Finite

end hilbertSum

end Adjointable

end TauCeti
