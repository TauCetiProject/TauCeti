/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Topology.MetricSpace.Holder

/-!
# The Banach space of global Hölder functions

This file equips bounded continuous Hölder functions with the norm

`‖f‖_[C^α] = ‖f‖_∞ + [f]_α`

and proves that this norm is complete when the codomain is complete.  The supremum term controls
the pointwise limit of a Cauchy sequence, while the Hölder term controls its increments uniformly.
Thus the limiting function is again Hölder and convergence holds in both terms of the norm.

The resulting Banach space is the zeroth-order member of the `C^{k,α}` scale used for Schauder
estimates.  The definition uses Mathlib's `MemHolder` and `nnHolderNorm` rather than introducing a
parallel notion of Hölder continuity.

## Main declarations

* `TauCeti.HolderSpace`: bounded continuous globally `α`-Hölder functions.
* `TauCeti.HolderSpace.instNormedAddCommGroup`: the supremum-plus-Hölder normed group structure.
* `TauCeti.HolderSpace.instCompleteSpace`: completeness when the codomain is complete.
* `TauCeti.HolderSpace.holderWith`, `TauCeti.HolderSpace.holderWith_nnnorm`: the Hölder bound
  with the canonical seminorm, and with the Hölder-space norm.
* `TauCeti.HolderSpace.holderOnWith_of_apply_eq`: a function agreeing on `s` with an element of
  the Hölder space of `s` is Hölder on `s` with constant its Hölder-space norm.
* `TauCeti.HolderSpace.exists_holderOnWith_closure`: for a positive exponent and a complete
  codomain, an element of the Hölder space of `s` extends to a function Hölder on the closure of
  `s`, with constant its Hölder-space norm.
  `TauCeti.HolderSpace.exists_holderOnWith_closure_and_norm_le` adds that the extension is bounded
  on the closure by that norm.
* `TauCeti.supportedHolderSubmodule`: the Hölder subspace supported in a prescribed set, which is
  closed (`TauCeti.isClosed_supportedHolderSubmodule`) and hence complete for a complete codomain.
  Its elements have compact support when the set is compact
  (`TauCeti.hasCompactSupport_of_mem_supportedHolderSubmodule`).
* `TauCeti.HolderSpace.constL`, `TauCeti.HolderSpace.evalCLM`, and
  `TauCeti.HolderSpace.toBoundedContinuousFunctionCLM`: continuous linear maps for constants,
  evaluation, and inclusion, with operator-norm bounds.
* `TauCeti.HolderSpace.holderWith_evalCLM`: evaluation is `α`-Hölder in the point, with constant
  one, in the operator norm, hence continuous in the point for `α > 0`
  (`TauCeti.HolderSpace.continuous_evalCLM`).
* `TauCeti.HolderSpace.isCompact_closure_range`: the values of a bounded Hölder function in a
  proper space form a relatively compact set, and
  `TauCeti.HolderSpace.eventually_forall_apply_mem`: nearby functions take their values in any
  given neighbourhood of its closure.
* `TauCeti.HolderSpace.castLIE`: transport along an equality of Hölder exponents as a linear
  isometric equivalence.
* `TauCeti.HolderSpace.compHolderL`: precomposition with a continuous `β`-Hölder map of constant
  `K` into `HolderSpace (α * β)`, of operator norm at most `max 1 (K ^ α)`.
* `TauCeti.HolderSpace.compLipschitzL`: precomposition with a `K`-Lipschitz map (the `β = 1`
  special case of `compHolderL`), of operator norm at most `max 1 (K ^ α)`, and
  `TauCeti.HolderSpace.compIsometryEquivLIE`, precomposition with an isometric equivalence, as a
  linear isometric equivalence.
* `TauCeti.HolderSpace.compLeftL`: postcomposition with a continuous linear map `g`, of operator
  norm at most `‖g‖`, and norm-preserving when `g` is a linear isometry; an element of
  `HolderSpace α X (ι → Y)` is determined by its coordinates
  (`TauCeti.HolderSpace.ext_compLeftL_proj`), and `TauCeti.HolderSpace.piEquivL` identifies it
  with the family of its coordinates.
* `TauCeti.HolderSpace.prodMkL`: the pairing of two Hölder functions into the Hölder space of the
  product, as a continuous linear map.
* `TauCeti.HolderSpace.norm_le_mul_norm_of_apply_eq`: an element whose values are those of `g`
  followed by a continuous linear map `L` has norm at most `‖L‖ * ‖g‖`.
* `TauCeti.HolderSpace.norm_le_norm_of_apply_comp`: an element whose values are those of `F` along
  a map `ι` with `edist (ι x) (ι y) ^ β ≤ edist x y ^ α` has norm at most `‖F‖`.
* `TauCeti.HolderSpace.ofHolderOnWith`: promotes a `HolderOnWith` map (`0 < α`) on a bounded set
  to `HolderSpace`.
* `TauCeti.HolderSpace.subtypeVal`: the inclusion `x ↦ x` of a bounded set, for `0 < α ≤ 1`.
* `TauCeti.HolderSpace.exists_apply_eq_and_norm_le_of_holderOnWith`: a bounded `HolderOnWith` map
  (`0 < α`) on any set agrees there with an element of `HolderSpace` of its closure.

## References

L. C. Evans, *Partial Differential Equations*, Section 5.1; D. Gilbarg and N. Trudinger,
*Elliptic Partial Differential Equations of Second Order*, Section 4.1.
-/

public section

noncomputable section

namespace TauCeti

open Filter Topology
open scoped NNReal BoundedContinuousFunction

universe u v

variable (α : ℝ≥0) (X : Type u) (Y : Type v) [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The space of bounded continuous globally `α`-Hölder functions, equipped below with the
supremum-plus-Hölder norm. The wrapper separates this norm from the inherited supremum norm on
the underlying submodule. -/
structure HolderSpace where
  /-- The underlying bounded continuous Hölder function. -/
  toHolderSubmodule : holderSubmodule (X := X) (Y := Y) ℝ α

namespace HolderSpace

variable {α : ℝ≥0} {X : Type u} {Y : Type v} [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

instance : CoeFun (HolderSpace α X Y) fun _ ↦ X → Y := ⟨fun f ↦ f.toHolderSubmodule.val⟩

/-- The underlying bounded continuous function. -/
def toBoundedContinuousFunction (f : HolderSpace α X Y) : X →ᵇ Y := f.toHolderSubmodule.val

/-- Promote a bounded continuous Hölder function to the Hölder space. -/
def ofBoundedContinuousFunction (f : X →ᵇ Y) (hf : MemHolder α (f : X → Y)) :
    HolderSpace α X Y :=
  ⟨⟨f, (mem_holderSubmodule_iff f).mpr hf⟩⟩

@[simp]
theorem toBoundedContinuousFunction_ofBoundedContinuousFunction (f : X →ᵇ Y)
    (hf : MemHolder α (f : X → Y)) :
    (ofBoundedContinuousFunction f hf).toBoundedContinuousFunction = f := (rfl)

@[simp]
theorem toBoundedContinuousFunction_apply (f : HolderSpace α X Y) (x : X) :
    f.toBoundedContinuousFunction x = f x := (rfl)

@[simp]
theorem coe_toBoundedContinuousFunction (f : HolderSpace α X Y) :
    (f.toBoundedContinuousFunction : X → Y) = f :=
  (rfl)

@[simp]
theorem ofBoundedContinuousFunction_apply (f : X →ᵇ Y) (hf : MemHolder α (f : X → Y))
    (x : X) : ofBoundedContinuousFunction f hf x = f x := (rfl)

/-- Every element of the bounded Hölder space is continuous, including at exponent zero. -/
theorem continuous (f : HolderSpace α X Y) : Continuous (f : X → Y) := by
  simpa using f.toBoundedContinuousFunction.continuous

/-- A Hölder-space element satisfies the global Hölder condition. -/
theorem memHolder (f : HolderSpace α X Y) :
    MemHolder α (f.toBoundedContinuousFunction : X → Y) :=
  (mem_holderSubmodule_iff f.toHolderSubmodule.val).mp f.toHolderSubmodule.property

@[simp]
theorem ofBoundedContinuousFunction_toBoundedContinuousFunction (f : HolderSpace α X Y) :
    ofBoundedContinuousFunction f.toBoundedContinuousFunction f.memHolder = f :=
  (rfl)

/-- Two Hölder-space elements are equal when they agree pointwise. -/
@[ext]
theorem ext {f g : HolderSpace α X Y} (h : ∀ x, f x = g x) : f = g := by
  cases f with
  | mk f =>
    cases g with
    | mk g =>
      congr 1
      apply Subtype.ext
      ext x
      exact h x

instance : Zero (HolderSpace α X Y) := ⟨⟨0⟩⟩

instance : Add (HolderSpace α X Y) := ⟨fun f g ↦ ⟨f.toHolderSubmodule + g.toHolderSubmodule⟩⟩

instance : Neg (HolderSpace α X Y) := ⟨fun f ↦ ⟨-f.toHolderSubmodule⟩⟩

instance : Sub (HolderSpace α X Y) := ⟨fun f g ↦ ⟨f.toHolderSubmodule - g.toHolderSubmodule⟩⟩

instance : SMul ℝ (HolderSpace α X Y) := ⟨fun c f ↦ ⟨c • f.toHolderSubmodule⟩⟩

instance : SMul ℕ (HolderSpace α X Y) := ⟨fun n f ↦ ⟨n • f.toHolderSubmodule⟩⟩

instance : SMul ℤ (HolderSpace α X Y) := ⟨fun n f ↦ ⟨n • f.toHolderSubmodule⟩⟩

@[simp] theorem toBoundedContinuousFunction_zero :
    (0 : HolderSpace α X Y).toBoundedContinuousFunction = 0 := (rfl)

@[simp] theorem toBoundedContinuousFunction_add (f g : HolderSpace α X Y) :
    (f + g).toBoundedContinuousFunction = f.toBoundedContinuousFunction +
      g.toBoundedContinuousFunction := (rfl)

@[simp] theorem toBoundedContinuousFunction_neg (f : HolderSpace α X Y) :
    (-f).toBoundedContinuousFunction = -f.toBoundedContinuousFunction := (rfl)

@[simp] theorem toBoundedContinuousFunction_sub (f g : HolderSpace α X Y) :
    (f - g).toBoundedContinuousFunction = f.toBoundedContinuousFunction -
      g.toBoundedContinuousFunction := (rfl)

@[simp] theorem toBoundedContinuousFunction_smul (c : ℝ) (f : HolderSpace α X Y) :
    (c • f).toBoundedContinuousFunction = c • f.toBoundedContinuousFunction := (rfl)

@[simp] theorem toBoundedContinuousFunction_nsmul (n : ℕ) (f : HolderSpace α X Y) :
    (n • f).toBoundedContinuousFunction = n • f.toBoundedContinuousFunction := (rfl)

@[simp] theorem toBoundedContinuousFunction_zsmul (n : ℤ) (f : HolderSpace α X Y) :
    (n • f).toBoundedContinuousFunction = n • f.toBoundedContinuousFunction := (rfl)

@[simp]
theorem zero_apply (x : X) : (0 : HolderSpace α X Y) x = 0 := (rfl)

@[simp]
theorem add_apply (f g : HolderSpace α X Y) (x : X) : (f + g) x = f x + g x := (rfl)

@[simp]
theorem sub_apply (f g : HolderSpace α X Y) (x : X) : (f - g) x = f x - g x := (rfl)

@[simp]
theorem smul_apply (c : ℝ) (f : HolderSpace α X Y) (x : X) : (c • f) x = c • f x := (rfl)

@[simp]
theorem neg_apply (f : HolderSpace α X Y) (x : X) : (-f) x = -f x := (rfl)

@[simp]
theorem nsmul_apply (n : ℕ) (f : HolderSpace α X Y) (x : X) : (n • f) x = n • f x := (rfl)

@[simp]
theorem zsmul_apply (n : ℤ) (f : HolderSpace α X Y) (x : X) : (n • f) x = n • f x := (rfl)

/-- A bounded Hölder function is Hölder with its canonical Hölder seminorm. -/
theorem holderWith (f : HolderSpace α X Y) :
    HolderWith (nnHolderNorm α (f : X → Y)) α (f : X → Y) := by
  simpa only [coe_toBoundedContinuousFunction] using f.memHolder.holderWith

/-- The underlying bounded continuous function determines a Hölder-space element. -/
theorem toBoundedContinuousFunction_injective :
    Function.Injective (toBoundedContinuousFunction : HolderSpace α X Y → X →ᵇ Y) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

instance : AddCommGroup (HolderSpace α X Y) :=
  Function.Injective.addCommGroup toBoundedContinuousFunction
    toBoundedContinuousFunction_injective toBoundedContinuousFunction_zero
    toBoundedContinuousFunction_add toBoundedContinuousFunction_neg
    toBoundedContinuousFunction_sub (fun f n ↦ toBoundedContinuousFunction_nsmul n f)
    (fun f n ↦ toBoundedContinuousFunction_zsmul n f)

instance : Module ℝ (HolderSpace α X Y) :=
  Function.Injective.module ℝ
    ({ toFun := toBoundedContinuousFunction
       map_zero' := toBoundedContinuousFunction_zero
       map_add' := toBoundedContinuousFunction_add } : HolderSpace α X Y →+ (X →ᵇ Y))
    toBoundedContinuousFunction_injective toBoundedContinuousFunction_smul

/-- The supremum-plus-Hölder norm, combining uniform size with the global Hölder seminorm. -/
instance instNorm : Norm (HolderSpace α X Y) where
  norm f := holderNorm α f.toBoundedContinuousFunction

/-- The Hölder-space norm is the supremum-plus-Hölder norm of the underlying bounded continuous
function. -/
theorem norm_eq_holderNorm (f : HolderSpace α X Y) :
    ‖f‖ = holderNorm α f.toBoundedContinuousFunction := (rfl)

/-- The Hölder-space norm is the sum of the supremum norm and the global Hölder seminorm. -/
theorem norm_def (f : HolderSpace α X Y) :
    ‖f‖ = ‖f.toBoundedContinuousFunction‖ +
      nnHolderNorm α (f.toBoundedContinuousFunction : X → Y) := by
  rw [norm_eq_holderNorm, holderNorm_def]

/-- The supremum-plus-Hölder norm makes `HolderSpace α X Y` a normed additive commutative
group. -/
instance instNormedAddCommGroup : NormedAddCommGroup (HolderSpace α X Y) :=
  let core : NormedSpace.Core ℝ (HolderSpace α X Y) :=
    { norm_nonneg := fun f ↦ by
        rw [norm_eq_holderNorm]
        exact holderNorm_nonneg f.toBoundedContinuousFunction
      norm_smul := fun c f ↦ by
        rw [norm_eq_holderNorm, norm_eq_holderNorm, toBoundedContinuousFunction_smul]
        exact holderNorm_smul c f.toBoundedContinuousFunction
      norm_triangle := fun f g ↦ by
        rw [norm_eq_holderNorm, norm_eq_holderNorm, norm_eq_holderNorm,
          toBoundedContinuousFunction_add]
        exact holderNorm_add_le f.toBoundedContinuousFunction g.toBoundedContinuousFunction
          f.memHolder g.memHolder
      norm_eq_zero_iff := fun f ↦ by
        constructor
        · intro hf
          apply ext
          intro x
          apply norm_eq_zero.mp
          exact le_antisymm
            ((f.toBoundedContinuousFunction.norm_coe_le_norm x).trans
              ((norm_le_holderNorm f.toBoundedContinuousFunction).trans_eq
                ((norm_eq_holderNorm f).symm.trans hf)))
            (norm_nonneg (f x))
        · rintro rfl
          rw [norm_eq_holderNorm, toBoundedContinuousFunction_zero]
          exact holderNorm_zero α }
  NormedAddCommGroup.ofCore core

/-- The supremum-plus-Hölder norm makes `HolderSpace α X Y` a normed space over `ℝ`. -/
instance instNormedSpace : NormedSpace ℝ (HolderSpace α X Y) :=
  { toModule := inferInstance
    norm_smul_le := fun c f ↦ by
      rw [norm_eq_holderNorm, norm_eq_holderNorm, toBoundedContinuousFunction_smul]
      exact (holderNorm_smul c f.toBoundedContinuousFunction).le }

/-- The supremum norm is controlled by the Hölder-space norm. -/
theorem norm_toBoundedContinuousFunction_le (f : HolderSpace α X Y) :
    ‖f.toBoundedContinuousFunction‖ ≤ ‖f‖ :=
  norm_le_holderNorm f.toBoundedContinuousFunction

/-- Forgetting the Hölder bound is a continuous linear map to bounded continuous functions. -/
def toBoundedContinuousFunctionCLM : HolderSpace α X Y →L[ℝ] (X →ᵇ Y) :=
  LinearMap.mkContinuous
    { toFun := toBoundedContinuousFunction
      map_add' := toBoundedContinuousFunction_add
      map_smul' := toBoundedContinuousFunction_smul } 1 fun f ↦ by
        rw [one_mul]
        exact norm_toBoundedContinuousFunction_le f

@[simp]
theorem toBoundedContinuousFunctionCLM_apply (f : HolderSpace α X Y) :
    toBoundedContinuousFunctionCLM f = f.toBoundedContinuousFunction := (rfl)

/-- Forgetting the Hölder bound has operator norm at most one. -/
theorem norm_toBoundedContinuousFunctionCLM_le_one :
    ‖toBoundedContinuousFunctionCLM (α := α) (X := X) (Y := Y)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Evaluation at a point as a continuous linear map on the Hölder space. -/
def evalCLM (x : X) : HolderSpace α X Y →L[ℝ] Y :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp toBoundedContinuousFunctionCLM

/-- Evaluation factors through the inclusion into bounded continuous functions. -/
theorem evalCLM_def (x : X) : evalCLM (α := α) (Y := Y) x =
    (BoundedContinuousFunction.evalCLM ℝ x).comp toBoundedContinuousFunctionCLM := (rfl)

@[simp]
theorem evalCLM_apply (x : X) (f : HolderSpace α X Y) : evalCLM x f = f x := by
  simp [evalCLM_def]

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → HolderSpace α X Y) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  simpa only [evalCLM_apply] using map_sum (evalCLM (α := α) (Y := Y) x) f s

/-- Every value is bounded by the supremum-plus-Hölder norm. -/
theorem norm_apply_le (f : HolderSpace α X Y) (x : X) : ‖f x‖ ≤ ‖f‖ := by
  simpa using (f.toBoundedContinuousFunction.norm_coe_le_norm x).trans
    f.norm_toBoundedContinuousFunction_le

/-- The values of a bounded Hölder function in a proper space form a relatively compact set. -/
theorem isCompact_closure_range [ProperSpace Y] (f : HolderSpace α X Y) :
    IsCompact (closure (Set.range f)) := by
  simpa using f.toBoundedContinuousFunction.isBounded_range.isCompact_closure

/-- If `U` is a neighbourhood of the closure of the values of a bounded Hölder function `f₀` in a
proper space, then every `f` close to `f₀` in the Hölder norm has all its values in `U`. -/
theorem eventually_forall_apply_mem [ProperSpace Y] (f₀ : HolderSpace α X Y) {U : Set Y}
    (hU : U ∈ 𝓝ˢ (closure (Set.range f₀))) : ∀ᶠ f in 𝓝 f₀, ∀ x, f x ∈ U := by
  obtain ⟨V, hVo, hKV, hVU⟩ := mem_nhdsSet_iff_exists.1 hU
  obtain ⟨δ, hδ, hsub⟩ := f₀.isCompact_closure_range.exists_thickening_subset_open hVo hKV
  filter_upwards [Metric.ball_mem_nhds f₀ hδ] with f hf x
  refine hVU (hsub (Metric.mem_thickening_iff.2
    ⟨f₀ x, subset_closure (Set.mem_range_self x), ?_⟩))
  rw [dist_eq_norm, ← sub_apply]
  exact ((f - f₀).norm_apply_le x).trans_lt (mem_ball_iff_norm.1 hf)

/-- A scalar Hölder function is bounded pointwise by its norm: `|c(p)| ≤ ‖c‖`. -/
theorem abs_apply_le_norm (c : HolderSpace α X ℝ) (p : X) : |c p| ≤ ‖c‖ :=
  (Real.norm_eq_abs _).symm.trans_le (norm_apply_le c p)

/-- A Hölder function bounded pointwise by `M` and `α`-Hölder with constant `K` has
supremum-plus-Hölder norm at most `M + K`. -/
theorem norm_le_of_norm_le_of_holderWith {f : HolderSpace α X Y} {M : ℝ} {K : ℝ≥0}
    (hM0 : 0 ≤ M) (hM : ∀ x, ‖f x‖ ≤ M) (hK : HolderWith K α f) : ‖f‖ ≤ M + K := by
  rw [norm_def]
  gcongr
  · exact (BoundedContinuousFunction.norm_le hM0).mpr fun x ↦ by simpa using hM x
  · simpa using hK.nnholderNorm_le

/-- A Hölder function bounded pointwise by `M` whose differences satisfy
`‖f x - f y‖ ≤ C dist(x, y)^α` has supremum-plus-Hölder norm at most `M + C`. -/
theorem norm_le_of_norm_le_of_norm_sub_le {f : HolderSpace α X Y} {M C : ℝ} (hM0 : 0 ≤ M)
    (hC0 : 0 ≤ C) (hM : ∀ x, ‖f x‖ ≤ M) (hC : ∀ x y, ‖f x - f y‖ ≤ C * dist x y ^ (α : ℝ)) :
    ‖f‖ ≤ M + C := by
  refine (norm_le_of_norm_le_of_holderWith (K := C.toNNReal) hM0 hM
    (holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_))).trans_eq ?_
  · simpa [Real.coe_toNNReal C hC0, dist_eq_norm] using hC x y
  · rw [Real.coe_toNNReal C hC0]

/-- An element of the `α`-Hölder space, `α ≤ 1`, on a subset of a normed group, bounded pointwise
by `M` and with `‖f z - f w‖ ≤ L ‖z - w‖`, has supremum-plus-Hölder norm at most `3 M + L`. -/
theorem norm_le_of_norm_le_of_lipschitz {V : Type*} [NormedAddCommGroup V] {s : Set V}
    (f : HolderSpace α s Y) {L M : ℝ} (hα : α ≤ 1) (hL0 : 0 ≤ L) (hM0 : 0 ≤ M)
    (hM : ∀ z, ‖f z‖ ≤ M) (hL : ∀ z w, ‖f z - f w‖ ≤ L * ‖(z : V) - w‖) : ‖f‖ ≤ 3 * M + L := by
  refine (norm_le_of_norm_le_of_holderWith hM0 hM
    (holderWith_of_norm_le_of_norm_sub_le hα hM hL)).trans ?_
  push_cast [Real.coe_toNNReal _ hL0, Real.coe_toNNReal _ hM0]
  linarith

/-- Evaluation has operator norm at most one. -/
theorem norm_evalCLM_le_one (x : X) : ‖evalCLM (α := α) (Y := Y) x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by simpa using f.norm_apply_le x

private theorem holderWith_sub_of_tendsto_of_norm_sub_le {u : ℕ → HolderSpace α X Y}
    {F : X →ᵇ Y} (hF : Tendsto (fun n ↦ (u n).toBoundedContinuousFunction) atTop (𝓝 F))
    (N : ℕ) (C : ℝ≥0) (hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ C) :
    HolderWith C α (fun x ↦ F x - u N x) := by
  refine HolderWith.of_tendsto (u := fun n x ↦ (u n).toBoundedContinuousFunction x - u N x)
    (fun x ↦ ((((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto F).comp hF).sub
      tendsto_const_nhds)) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hseminorm :
      nnHolderNorm α ((u n - u N).toBoundedContinuousFunction : X → Y) ≤ C := by
    exact_mod_cast (nnHolderNorm_le_holderNorm
      (u n - u N).toBoundedContinuousFunction).trans (hbound n hn)
  exact (u n - u N).memHolder.holderWith.mono hseminorm

private theorem norm_sub_limit_toBoundedContinuousFunction_le
    {u : ℕ → HolderSpace α X Y} {F : X →ᵇ Y}
    (hF : Tendsto (fun n ↦ (u n).toBoundedContinuousFunction) atTop (𝓝 F))
    (N : ℕ) (C : ℝ) (hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ C) :
    ‖F - (u N).toBoundedContinuousFunction‖ ≤ C := by
  rw [← dist_eq_norm]
  refine le_of_tendsto (hF.dist tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  calc
    dist (u n).toBoundedContinuousFunction (u N).toBoundedContinuousFunction =
        ‖(u n - u N).toBoundedContinuousFunction‖ := by
      rw [dist_eq_norm, toBoundedContinuousFunction_sub]
    _ ≤ ‖u n - u N‖ := norm_toBoundedContinuousFunction_le _
    _ ≤ C := hbound n hn

/-- The limit in `X →ᵇ Y` of a Cauchy sequence of Hölder functions is Hölder. -/
private theorem memHolder_of_tendsto_of_cauchySeq {u : ℕ → HolderSpace α X Y} {F : X →ᵇ Y}
    (hu : CauchySeq u) (hF : Tendsto (fun n ↦ (u n).toBoundedContinuousFunction) atTop (𝓝 F)) :
    MemHolder α (F : X → Y) := by
  rcases Metric.cauchySeq_iff.mp hu 1 zero_lt_one with ⟨N, hN⟩
  have hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ (1 : ℝ) := fun n hn ↦ by
    simpa only [dist_eq_norm] using (hN n hn N le_rfl).le
  have h :=
    (holderWith_sub_of_tendsto_of_norm_sub_le hF N 1 hbound).memHolder.add (u N).memHolder
  have heq :
      ((fun x ↦ F x - u N x) + ((u N).toBoundedContinuousFunction : X → Y)) = (F : X → Y) := by
    funext x
    exact sub_add_cancel (F x) (u N x)
  rwa [heq] at h

/-- If `‖u n - u N‖ ≤ C` for all `n ≥ N` and `u` converges to `F` in `X →ᵇ Y`, then `u N` is within
`2 * C` of the Hölder limit of `u`. -/
private theorem norm_sub_ofBoundedContinuousFunction_le {u : ℕ → HolderSpace α X Y} {F : X →ᵇ Y}
    (hF : Tendsto (fun n ↦ (u n).toBoundedContinuousFunction) atTop (𝓝 F))
    (hholderF : MemHolder α (F : X → Y)) (N : ℕ) (C : ℝ≥0) (hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ C) :
    ‖u N - ofBoundedContinuousFunction F hholderF‖ ≤ 2 * C := by
  have hfF : (ofBoundedContinuousFunction F hholderF).toBoundedContinuousFunction = F :=
    toBoundedContinuousFunction_ofBoundedContinuousFunction F hholderF
  have hseminorm : nnHolderNorm α
      ((ofBoundedContinuousFunction F hholderF - u N).toBoundedContinuousFunction : X → Y) ≤ C := by
    rw [toBoundedContinuousFunction_sub, hfF]
    exact (holderWith_sub_of_tendsto_of_norm_sub_le hF N C hbound).nnholderNorm_le
  have hsup :
      ‖(ofBoundedContinuousFunction F hholderF - u N).toBoundedContinuousFunction‖ ≤ C := by
    rw [toBoundedContinuousFunction_sub, hfF]
    exact_mod_cast norm_sub_limit_toBoundedContinuousFunction_le hF N C hbound
  rw [norm_sub_rev, norm_def]
  calc
    _ ≤ (C : ℝ) + C := add_le_add hsup (by exact_mod_cast hseminorm)
    _ = 2 * (C : ℝ) := by ring

/-- Bounded global `α`-Hölder functions form a Banach space when the codomain is Banach. -/
instance instCompleteSpace [CompleteSpace Y] : CompleteSpace (HolderSpace α X Y) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hu' : CauchySeq (fun n ↦ (u n).toBoundedContinuousFunction) :=
      (toBoundedContinuousFunctionCLM (α := α) (X := X) (Y := Y)).uniformContinuous.comp_cauchySeq
        hu
    obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hu'
    refine ⟨ofBoundedContinuousFunction F (memHolder_of_tendsto_of_cauchySeq hu hF),
      Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    let C : ℝ≥0 := ⟨ε / 4, div_nonneg hε.le (by norm_num)⟩
    have hC : (C : ℝ) = ε / 4 := rfl
    rcases Metric.cauchySeq_iff.mp hu (ε / 4) (div_pos hε (by norm_num)) with ⟨N, hN⟩
    have hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ C := fun n hn ↦ by
      rw [hC]
      simpa only [dist_eq_norm] using (hN n hn N le_rfl).le
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    calc
      ‖u n - ofBoundedContinuousFunction F _‖ =
          ‖(u n - u N) + (u N - ofBoundedContinuousFunction F _)‖ := congrArg norm (by abel)
      _ ≤ ‖u n - u N‖ + ‖u N - ofBoundedContinuousFunction F _‖ := norm_add_le _ _
      _ ≤ C + 2 * C := add_le_add (hbound n hn)
        (norm_sub_ofBoundedContinuousFunction_le hF _ N C hbound)
      _ < ε := by
        rw [hC]
        linarith

/-- The Hölder seminorm is controlled by the Hölder-space norm. -/
theorem nnHolderNorm_le (f : HolderSpace α X Y) :
    (nnHolderNorm α (f.toBoundedContinuousFunction : X → Y) : ℝ) ≤ ‖f‖ :=
  nnHolderNorm_le_holderNorm f.toBoundedContinuousFunction

/-- A bounded Hölder function is Hölder with constant its Hölder-space norm. -/
theorem holderWith_nnnorm (f : HolderSpace α X Y) : HolderWith ‖f‖₊ α f :=
  f.holderWith.mono f.nnHolderNorm_le

/-- Evaluation depends `α`-Hölder continuously on the point, with constant one, in the operator
norm: `‖evalCLM x - evalCLM y‖ ≤ dist x y ^ α`, since every element of the space is `α`-Hölder
with constant its norm. -/
theorem holderWith_evalCLM : HolderWith 1 α (evalCLM (α := α) (X := X) (Y := Y)) :=
  holderOnWith_univ.mp <| HolderOnWith.of_dist_le fun x _ y _ ↦ by
    rw [dist_eq_norm, NNReal.coe_one, one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    simpa [← dist_eq_norm, mul_comm] using f.holderWith_nnnorm.dist_le x y

/-- For a positive exponent, evaluation is continuous in the point, in the operator norm. -/
theorem continuous_evalCLM (hα : 0 < α) :
    Continuous (evalCLM (α := α) (X := X) (Y := Y)) :=
  holderWith_evalCLM.continuous hα

/-- A function equal on `s` to an element `f` of the Hölder space of `s` is `α`-Hölder on `s` with
constant the Hölder-space norm of `f`. This reads Hölder bounds on a subset off Hölder-space
elements on that subset. -/
theorem holderOnWith_of_apply_eq {s : Set X} {g : X → Y} (f : HolderSpace α s Y)
    (hf : ∀ x : s, f x = g x) : HolderOnWith ‖f‖₊ α g s := by
  rw [← HolderWith.restrict_iff]
  have he : s.domRestrict g = ⇑f := funext fun x ↦ (hf x).symm
  rw [he]
  exact f.holderWith_nnnorm

/-- An element `f` of the Hölder space of a set `s`, with a positive exponent and complete values,
extends to a function on `X` which is `α`-Hölder on the closure of `s` with constant the
Hölder-space norm of `f`. -/
theorem exists_holderOnWith_closure [CompleteSpace Y] (hα : 0 < α) {s : Set X}
    (f : HolderSpace α s Y) :
    ∃ g : X → Y, (∀ x : s, g x = f x) ∧ HolderOnWith ‖f‖₊ α g (closure s) := by
  set g₀ : X → Y := Function.extend Subtype.val f 0
  have hg₀ (x : s) : g₀ x = f x := Subtype.val_injective.extend_apply _ _ x
  obtain ⟨g, hgg₀, hg⟩ :=
    (f.holderOnWith_of_apply_eq fun x ↦ (hg₀ x).symm).exists_eqOn_holderOnWith_closure hα
  exact ⟨g, fun x ↦ (hgg₀ x.property).trans (hg₀ x), hg⟩

/-- An element `f` of the Hölder space of a set `s`, with a positive exponent and complete values,
extends to a function on `X` which is `α`-Hölder on the closure of `s` with constant the
Hölder-space norm of `f`, and bounded there by that norm. -/
theorem exists_holderOnWith_closure_and_norm_le [CompleteSpace Y] (hα : 0 < α) {s : Set X}
    (f : HolderSpace α s Y) :
    ∃ g : X → Y, (∀ x : s, g x = f x) ∧ HolderOnWith ‖f‖₊ α g (closure s) ∧
      ∀ x ∈ closure s, ‖g x‖ ≤ ‖f‖ := by
  obtain ⟨g, hg, hgH⟩ := f.exists_holderOnWith_closure hα
  refine ⟨g, hg, hgH, fun x hx ↦ ?_⟩
  -- The bound passes from `s` to its closure by continuity.
  refine le_on_closure (f := fun x ↦ ‖g x‖) (g := fun _ ↦ ‖f‖) (fun y hy ↦ ?_)
    (hgH.continuousOn hα).norm continuousOn_const hx
  rw [hg ⟨y, hy⟩]
  exact f.norm_apply_le _

/-- A constant function as an element of the bounded Hölder space. -/
def const (c : Y) : HolderSpace α X Y :=
  ofBoundedContinuousFunction (BoundedContinuousFunction.const X c) memHolder_const

@[simp]
theorem toBoundedContinuousFunction_const (c : Y) :
    (const (α := α) (X := X) c).toBoundedContinuousFunction =
      BoundedContinuousFunction.const X c := (rfl)

@[simp]
theorem const_apply (c : Y) (x : X) : const (α := α) c x = c := (rfl)

/-- The Hölder norm of a constant is at most the norm of its value, even on an empty domain. -/
theorem norm_const_le (c : Y) : ‖const (α := α) (X := X) c‖ ≤ ‖c‖ := by
  rw [norm_def, toBoundedContinuousFunction_const]
  have h : nnHolderNorm α ((BoundedContinuousFunction.const X c) : X → Y) = 0 :=
    nnHolderNorm_const X α c
  rw [h, NNReal.coe_zero, add_zero]
  exact BoundedContinuousFunction.norm_const_le c

/-- On a nonempty domain, constant functions have exactly the norm of their value. -/
@[simp]
theorem norm_const [Nonempty X] (c : Y) : ‖const (α := α) (X := X) c‖ = ‖c‖ := by
  refine le_antisymm (norm_const_le c) ?_
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ((const (α := α) c).toBoundedContinuousFunction.norm_coe_le_norm x).trans
    (const c).norm_toBoundedContinuousFunction_le

@[simp]
theorem const_zero : const (α := α) (X := X) (0 : Y) = 0 := by
  ext
  rfl

@[simp]
theorem const_add (c d : Y) :
    const (α := α) (X := X) (c + d) = const c + const d := by
  apply toBoundedContinuousFunction_injective
  ext x
  simp

@[simp]
theorem const_smul (c : ℝ) (d : Y) :
    const (α := α) (X := X) (c • d) = c • const d := by
  apply toBoundedContinuousFunction_injective
  ext x
  simp

/-- The continuous linear map assigning a constant bounded Hölder function to each value. -/
def constL : Y →L[ℝ] HolderSpace α X Y :=
  LinearMap.mkContinuous
    { toFun := const
      map_add' := const_add
      map_smul' := const_smul } 1 fun c ↦ by simpa using norm_const_le (α := α) (X := X) c

@[simp]
theorem constL_apply (c : Y) : constL (α := α) (X := X) c = const c := (rfl)

/-- The constant map has operator norm at most one, including on an empty domain. -/
theorem norm_constL_le_one : ‖constL (α := α) (X := X) (Y := Y)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- On a nonempty domain with nontrivial values, the constant map has operator norm one. -/
@[simp]
theorem norm_constL [Nonempty X] [Nontrivial Y] :
    ‖constL (α := α) (X := X) (Y := Y)‖ = 1 :=
  ContinuousLinearMap.homothety_norm _ (by simp)

/-- On a nonempty domain with nontrivial values, the inclusion has operator norm one. -/
@[simp]
theorem norm_toBoundedContinuousFunctionCLM [Nonempty X] [Nontrivial Y] :
    ‖toBoundedContinuousFunctionCLM (α := α) (X := X) (Y := Y)‖ = 1 := by
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  refine le_antisymm norm_toBoundedContinuousFunctionCLM_le_one ?_
  have h := (toBoundedContinuousFunctionCLM (α := α) (X := X)).le_opNorm (const y)
  simpa only [toBoundedContinuousFunctionCLM_apply, toBoundedContinuousFunction_const,
    BoundedContinuousFunction.norm_const_eq, norm_const,
    le_mul_iff_one_le_left (norm_pos_iff.mpr hy)] using h

/-- With nontrivial values, evaluation has operator norm one. -/
@[simp]
theorem norm_evalCLM [Nontrivial Y] (x : X) : ‖evalCLM (α := α) (Y := Y) x‖ = 1 := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  refine le_antisymm (norm_evalCLM_le_one x) ?_
  have h := (evalCLM (α := α) x).le_opNorm (const y)
  simpa only [evalCLM_apply, const_apply, norm_const,
    le_mul_iff_one_le_left (norm_pos_iff.mpr hy)] using h

@[simp]
theorem evalCLM_comp_constL (x : X) :
    (evalCLM (α := α) (Y := Y) x).comp constL = ContinuousLinearMap.id ℝ Y := by
  ext y
  simp

/-- Changing the Hölder exponent along an equality `α = β`, as a linear isometric equivalence. -/
def castLIE {β : ℝ≥0} (h : α = β) : HolderSpace α X Y ≃ₗᵢ[ℝ] HolderSpace β X Y where
  toFun f := ofBoundedContinuousFunction f.toBoundedContinuousFunction (h ▸ f.memHolder)
  invFun f := ofBoundedContinuousFunction f.toBoundedContinuousFunction (h.symm ▸ f.memHolder)
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl
  norm_map' f := by
    subst h
    rfl

@[simp]
theorem castLIE_apply {β : ℝ≥0} (h : α = β) (f : HolderSpace α X Y) (x : X) :
    castLIE h f x = f x := (rfl)

@[simp]
theorem toBoundedContinuousFunction_castLIE {β : ℝ≥0} (h : α = β) (f : HolderSpace α X Y) :
    (castLIE h f).toBoundedContinuousFunction = f.toBoundedContinuousFunction := (rfl)

@[simp]
theorem castLIE_symm {β : ℝ≥0} (h : α = β) :
    (castLIE (α := α) (X := X) (Y := Y) h).symm = castLIE h.symm := (rfl)

section compHolder

variable {X' : Type*} [MetricSpace X'] {K β : ℝ≥0}

/-- Precomposition with a continuous `β`-Hölder map of constant `K`, as a continuous linear map
from `HolderSpace α X Y` to `HolderSpace (α * β) X' Y`. -/
def compHolderL (g : X' → X) (hg_cont : Continuous g) (hg : HolderWith K β g) :
    HolderSpace α X Y →L[ℝ] HolderSpace (α * β) X' Y :=
  LinearMap.mkContinuous
    { toFun f := ofBoundedContinuousFunction
        (f.toBoundedContinuousFunction.compContinuous ⟨g, hg_cont⟩) (by
          simpa only [BoundedContinuousFunction.coe_compContinuous, ContinuousMap.coe_mk] using
            (f.memHolder.holderWith.comp hg).memHolder)
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl }
    (max 1 ((K : ℝ) ^ (α : ℝ))) fun f ↦ by
      have h₁ := BoundedContinuousFunction.norm_compContinuous_le
        f.toBoundedContinuousFunction ⟨g, hg_cont⟩
      -- The Hölder seminorm grows by at most the factor `K ^ α`, since `g` has constant `K`.
      have h₂ : (nnHolderNorm (α * β) ((f : X → Y) ∘ g) : ℝ) ≤
          nnHolderNorm α (f : X → Y) * (K : ℝ) ^ (α : ℝ) := by
        have h := f.holderWith.memHolder.nnHolderNorm_comp_le hg.memHolder
        exact_mod_cast h.trans (by gcongr; exact hg.nnholderNorm_le)
      have hM₁ : (1 : ℝ) ≤ max 1 ((K : ℝ) ^ (α : ℝ)) := le_max_left _ _
      have hMK : (K : ℝ) ^ (α : ℝ) ≤ max 1 ((K : ℝ) ^ (α : ℝ)) := le_max_right _ _
      have hH : (0 : ℝ) ≤ nnHolderNorm α (f : X → Y) := NNReal.coe_nonneg _
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_def, norm_def f,
        toBoundedContinuousFunction_ofBoundedContinuousFunction,
        BoundedContinuousFunction.coe_compContinuous, ContinuousMap.coe_mk,
        coe_toBoundedContinuousFunction]
      nlinarith [norm_nonneg f.toBoundedContinuousFunction]

variable {g : X' → X}

@[simp]
theorem compHolderL_apply (hg_cont : Continuous g) (hg : HolderWith K β g)
    (f : HolderSpace α X Y) (x : X') :
    compHolderL g hg_cont hg f x = f (g x) := (rfl)

@[simp]
theorem toBoundedContinuousFunction_compHolderL (hg_cont : Continuous g) (hg : HolderWith K β g)
    (f : HolderSpace α X Y) : (compHolderL g hg_cont hg f).toBoundedContinuousFunction =
      f.toBoundedContinuousFunction.compContinuous ⟨g, hg_cont⟩ := (rfl)

/-- Precomposition with a continuous `β`-Hölder map of constant `K` has operator norm at most
`max 1 (K ^ α)`. -/
theorem norm_compHolderL_le (hg_cont : Continuous g) (hg : HolderWith K β g) :
    ‖compHolderL (α := α) (Y := Y) g hg_cont hg‖ ≤ max 1 ((K : ℝ) ^ (α : ℝ)) :=
  LinearMap.mkContinuous_norm_le _ (le_max_of_le_left zero_le_one) _

/-- Precomposition with a continuous `β`-Hölder map of constant `1` does not increase the
Hölder-space norm. -/
theorem norm_compHolderL_le_one (hg_cont : Continuous g) (hg : HolderWith 1 β g) :
    ‖compHolderL (α := α) (Y := Y) g hg_cont hg‖ ≤ 1 := by
  simpa using norm_compHolderL_le (α := α) (Y := Y) hg_cont hg

/-- Precomposing a Hölder function with a continuous `β`-Hölder map of constant `1` does not
increase its norm. -/
theorem norm_compHolderL_apply_le (hg_cont : Continuous g) (hg : HolderWith 1 β g)
    (f : HolderSpace α X Y) :
    ‖compHolderL g hg_cont hg f‖ ≤ ‖f‖ := by
  simpa using (compHolderL g hg_cont hg).le_of_opNorm_le (norm_compHolderL_le_one hg_cont hg) f

/-- Precomposition with a `K`-Lipschitz map, as a continuous linear map between bounded Hölder
spaces of the same exponent. -/
def compLipschitzL (g : X' → X) (hg : LipschitzWith K g) :
    HolderSpace α X Y →L[ℝ] HolderSpace α X' Y :=
  (castLIE (mul_one α)).toLinearIsometry.toContinuousLinearMap.comp
    (compHolderL g hg.continuous (holderWith_one.2 hg))

@[simp]
theorem compLipschitzL_apply (hg : LipschitzWith K g) (f : HolderSpace α X Y) (x : X') :
    compLipschitzL g hg f x = f (g x) := (rfl)

@[simp]
theorem compLipschitzL_id (hg : LipschitzWith K (id : X → X)) :
    compLipschitzL (α := α) (Y := Y) id hg = ContinuousLinearMap.id ℝ (HolderSpace α X Y) := by
  ext; simp

@[simp]
theorem toBoundedContinuousFunction_compLipschitzL (hg : LipschitzWith K g)
    (f : HolderSpace α X Y) : (compLipschitzL g hg f).toBoundedContinuousFunction =
      f.toBoundedContinuousFunction.compContinuous ⟨g, hg.continuous⟩ := (rfl)

/-- Precomposition with a `K`-Lipschitz map has operator norm at most `max 1 (K ^ α)`. -/
theorem norm_compLipschitzL_le (hg : LipschitzWith K g) :
    ‖compLipschitzL (α := α) (Y := Y) g hg‖ ≤ max 1 ((K : ℝ) ^ (α : ℝ)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left zero_le_one) fun f ↦ ?_
  simpa [compLipschitzL] using
    (compHolderL (α := α) (Y := Y) g hg.continuous (holderWith_one.2 hg)).le_of_opNorm_le
      (norm_compHolderL_le hg.continuous (holderWith_one.2 hg)) f

/-- Precomposition with a `1`-Lipschitz map, for instance an isometry or the inclusion of a
subspace, does not increase the Hölder-space norm. -/
theorem norm_compLipschitzL_le_one (hg : LipschitzWith 1 g) :
    ‖compLipschitzL (α := α) (Y := Y) g hg‖ ≤ 1 := by
  simpa using norm_compLipschitzL_le (α := α) (Y := Y) hg

/-- Precomposing a Hölder function with a `1`-Lipschitz map does not increase its norm. -/
theorem norm_compLipschitzL_apply_le (hg : LipschitzWith 1 g) (f : HolderSpace α X Y) :
    ‖compLipschitzL g hg f‖ ≤ ‖f‖ := by
  simpa using (compLipschitzL g hg).le_of_opNorm_le (norm_compLipschitzL_le_one hg) f

variable (α Y) in
/-- Precomposition with an isometric equivalence `g : X' ≃ᵢ X`, as a linear isometric equivalence
between bounded Hölder spaces of the same exponent. Its inverse is precomposition with
`g.symm`. -/
def compIsometryEquivLIE (g : X' ≃ᵢ X) : HolderSpace α X Y ≃ₗᵢ[ℝ] HolderSpace α X' Y :=
  LinearIsometryEquiv.ofBounds
    { (compLipschitzL (α := α) (Y := Y) g g.isometry.lipschitzWith).toLinearMap with
      invFun := compLipschitzL g.symm g.symm.isometry.lipschitzWith
      left_inv f := ext fun x ↦ by simp
      right_inv f := ext fun x ↦ by simp }
    (fun f ↦ by simpa using norm_compLipschitzL_apply_le g.isometry.lipschitzWith f)
    (fun f ↦ by simpa using norm_compLipschitzL_apply_le g.symm.isometry.lipschitzWith f)

@[simp]
theorem compIsometryEquivLIE_apply (g : X' ≃ᵢ X) (f : HolderSpace α X Y) (x : X') :
    compIsometryEquivLIE α Y g f x = f (g x) := (rfl)

@[simp]
theorem compIsometryEquivLIE_symm (g : X' ≃ᵢ X) :
    (compIsometryEquivLIE α Y g).symm = compIsometryEquivLIE α Y g.symm := (rfl)

/-- Precomposing with an isometric equivalence agrees with `compLipschitzL` for its Lipschitz
constant `1`. -/
theorem compIsometryEquivLIE_eq_compLipschitzL (g : X' ≃ᵢ X) (f : HolderSpace α X Y) :
    compIsometryEquivLIE α Y g f = compLipschitzL g g.isometry.lipschitzWith f := (rfl)

end compHolder

section compLeft

variable {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

/-- Postcomposition with a continuous linear map `g`, as a continuous linear map between bounded
Hölder spaces of the same exponent. -/
def compLeftL (g : Y →L[ℝ] Y') : HolderSpace α X Y →L[ℝ] HolderSpace α X Y' :=
  LinearMap.mkContinuous
    { toFun f := ofBoundedContinuousFunction
        (g.compLeftContinuousBounded X f.toBoundedContinuousFunction) (by
          have h := (holderWith_one.2 g.lipschitzWith).comp f.memHolder.holderWith
          rw [NNReal.coe_one, one_mul] at h
          have e : ⇑(g.compLeftContinuousBounded X f.toBoundedContinuousFunction) =
              ⇑g ∘ ⇑f.toBoundedContinuousFunction :=
            funext fun x ↦ g.compLeftContinuousBounded_apply _ x
          rw [e]
          exact h.memHolder)
      map_add' f₁ f₂ := by ext; simp [ofBoundedContinuousFunction_apply]
      map_smul' c f := by ext; simp [ofBoundedContinuousFunction_apply] }
    ‖g‖ fun f ↦ by
      have hH : HolderWith (‖g‖₊ * nnHolderNorm α (f : X → Y)) α (fun x ↦ g (f x)) := by
        have h := (holderWith_one.2 g.lipschitzWith).comp f.holderWith
        rwa [NNReal.coe_one, NNReal.rpow_one, one_mul] at h
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      refine (norm_le_of_norm_le_of_holderWith (M := ‖g‖ * ‖f.toBoundedContinuousFunction‖)
        (K := ‖g‖₊ * nnHolderNorm α (f : X → Y)) (by positivity) (fun x ↦ ?_) ?_).trans ?_
      · rw [ofBoundedContinuousFunction_apply, g.compLeftContinuousBounded_apply]
        exact g.le_of_opNorm_le_of_le le_rfl (f.toBoundedContinuousFunction.norm_coe_le_norm x)
      · convert hH using 1
        exact funext fun x ↦ g.compLeftContinuousBounded_apply _ x
      · rw [norm_def f, mul_add, coe_toBoundedContinuousFunction]
        push_cast
        exact le_rfl

@[simp]
theorem compLeftL_apply (g : Y →L[ℝ] Y') (f : HolderSpace α X Y) (x : X) :
    compLeftL g f x = g (f x) := by
  simp [compLeftL, ofBoundedContinuousFunction_apply]

/-- Postcomposition with a continuous linear map `g` has operator norm at most `‖g‖`. -/
theorem norm_compLeftL_le (g : Y →L[ℝ] Y') : ‖compLeftL (α := α) (X := X) g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

/-- Postcomposition with a linear isometry preserves the Hölder-space norm. -/
theorem norm_compLeftL_linearIsometry (e : Y →ₗᵢ[ℝ] Y') (f : HolderSpace α X Y) :
    ‖compLeftL e.toContinuousLinearMap f‖ = ‖f‖ := by
  have hcoe : ((compLeftL e.toContinuousLinearMap f).toBoundedContinuousFunction : X → Y') =
      e ∘ f.toBoundedContinuousFunction := by
    ext x
    simp
  have hsup : ‖(compLeftL e.toContinuousLinearMap f).toBoundedContinuousFunction‖ =
      ‖f.toBoundedContinuousFunction‖ := by
    simp only [BoundedContinuousFunction.norm_eq_iSup_norm, hcoe, Function.comp_apply,
      LinearIsometry.norm_map]
  rw [norm_def, norm_def, hsup, hcoe, nnHolderNorm, nnHolderNorm, eHolderNorm, eHolderNorm]
  simp only [HolderWith, Function.comp_apply, LinearIsometry.edist_map]

/-- If the values of `f` are those of `g` under a `1`-Lipschitz map `e` that does not increase
norms, then `‖f‖ ≤ ‖g‖`. The map `e` need not be linear. -/
theorem norm_le_norm_of_apply_eq_comp {f : HolderSpace α X Y'} {g : HolderSpace α X Y}
    {e : Y → Y'} (he : LipschitzWith 1 e) (hn : ∀ y, ‖e y‖ ≤ ‖y‖) (h : ∀ x, f x = e (g x)) :
    ‖f‖ ≤ ‖g‖ := by
  rw [norm_def g, coe_toBoundedContinuousFunction]
  refine norm_le_of_norm_le_of_holderWith (norm_nonneg _) (fun x ↦ ?_) fun x y ↦ ?_
  · rw [h, ← toBoundedContinuousFunction_apply]
    exact (hn _).trans (g.toBoundedContinuousFunction.norm_coe_le_norm x)
  · have he' := he (g x) (g y)
    rw [ENNReal.coe_one, one_mul] at he'
    rw [h, h]
    exact he'.trans (g.holderWith x y)

/-- If the values of `f` are those of `g` followed by a continuous linear map `L`, then
`‖f‖ ≤ ‖L‖ * ‖g‖`. -/
theorem norm_le_mul_norm_of_apply_eq (L : Y →L[ℝ] Y') {f : HolderSpace α X Y'}
    {g : HolderSpace α X Y} (h : ∀ x, f x = L (g x)) : ‖f‖ ≤ ‖L‖ * ‖g‖ := by
  rw [show f = compLeftL L g from ext fun x ↦ by rw [h, compLeftL_apply]]
  exact (compLeftL L).le_of_opNorm_le (norm_compLeftL_le L) g

/-- The pairing `(f, g) ↦ (x ↦ (f x, g x))` of two bounded Hölder functions, as a continuous
linear map into the bounded Hölder space of the product. -/
def prodMkL : HolderSpace α X Y × HolderSpace α X Y' →L[ℝ] HolderSpace α X (Y × Y') :=
  compLeftL (.inl ℝ Y Y') ∘L .fst ℝ _ _ + compLeftL (.inr ℝ Y Y') ∘L .snd ℝ _ _

@[simp]
theorem prodMkL_apply (q : HolderSpace α X Y × HolderSpace α X Y') (x : X) :
    prodMkL q x = (q.1 x, q.2 x) := by
  simp [prodMkL]

/-- An element of `HolderSpace α X (ι → Y)` is determined by its coordinates. -/
theorem ext_compLeftL_proj {ι : Type*} [Fintype ι] {f f' : HolderSpace α X (ι → Y)}
    (h : ∀ i, compLeftL (.proj (R := ℝ) (φ := fun _ : ι ↦ Y) i) f =
      compLeftL (.proj (R := ℝ) (φ := fun _ : ι ↦ Y) i) f') :
    f = f' :=
  ext fun x ↦ funext fun i ↦ by simpa using congrArg (· x) (h i)

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `i`-th coordinate of the element of `HolderSpace α X (ι → Y)` with coordinates `f j` is
`f i`. -/
theorem compLeftL_proj_sum_compLeftL_single (f : ι → HolderSpace α X Y) (i : ι) :
    compLeftL (.proj (R := ℝ) (φ := fun _ : ι ↦ Y) i)
      (∑ j, compLeftL (.single ℝ (fun _ ↦ Y) j) (f j)) = f i :=
  ext fun x ↦ by simp [sum_apply, Pi.single_apply]

/-- An element of `HolderSpace α X (ι → Y)` is the sum of its coordinates, each put back in its
place. -/
theorem sum_compLeftL_single_compLeftL_proj (f : HolderSpace α X (ι → Y)) :
    ∑ i, compLeftL (.single ℝ (fun _ ↦ Y) i)
      (compLeftL (.proj (R := ℝ) (φ := fun _ : ι ↦ Y) i) f) = f :=
  ext_compLeftL_proj fun i ↦ compLeftL_proj_sum_compLeftL_single _ i

variable (α X Y ι) in
/-- A Hölder map into a finite product `ι → Y` is the family of its coordinates: postcomposition
with the coordinate projections is a continuous linear equivalence from `HolderSpace α X (ι → Y)`
onto `ι → HolderSpace α X Y`, whose inverse puts the coordinates back in their places. -/
def piEquivL : HolderSpace α X (ι → Y) ≃L[ℝ] (ι → HolderSpace α X Y) :=
  .ofContinuousLinearMap
    (ContinuousLinearMap.pi fun i ↦ compLeftL (.proj (R := ℝ) (φ := fun _ : ι ↦ Y) i))
    (∑ i, compLeftL (.single ℝ (fun _ ↦ Y) i) ∘L ContinuousLinearMap.proj i)
    (ContinuousLinearMap.ext fun f ↦ funext fun i ↦ by
      simpa using compLeftL_proj_sum_compLeftL_single f i)
    (ContinuousLinearMap.ext fun f ↦ by simpa using sum_compLeftL_single_compLeftL_proj f)

/-- The `i`-th component of `TauCeti.HolderSpace.piEquivL` is the `i`-th coordinate. -/
@[simp]
theorem piEquivL_apply (f : HolderSpace α X (ι → Y)) (i : ι) :
    piEquivL α X Y ι f i = compLeftL (.proj (R := ℝ) (φ := fun _ : ι ↦ Y) i) f :=
  (rfl)

/-- The inverse of `TauCeti.HolderSpace.piEquivL` puts the coordinates back in their places. -/
@[simp]
theorem piEquivL_symm_apply (f : ι → HolderSpace α X Y) :
    (piEquivL α X Y ι).symm f = ∑ i, compLeftL (.single ℝ (fun _ ↦ Y) i) (f i) := by
  simp [piEquivL]

end Pi

end compLeft

/-- If the values of `f` are those of `F` along a map `ι : X → Z` satisfying
`edist (ι x) (ι y) ^ β ≤ edist x y ^ α`, then `‖f‖ ≤ ‖F‖`. -/
theorem norm_le_norm_of_apply_comp {β : ℝ≥0} {Z : Type*} [MetricSpace Z]
    {f : HolderSpace α X Y} {F : HolderSpace β Z Y} {ι : X → Z} (h : ∀ x, f x = F (ι x))
    (hedist : ∀ x y, edist (ι x) (ι y) ^ (β : ℝ) ≤ edist x y ^ (α : ℝ)) :
    ‖f‖ ≤ ‖F‖ := by
  rw [norm_def F, coe_toBoundedContinuousFunction]
  refine norm_le_of_norm_le_of_holderWith (norm_nonneg _) (fun x ↦ ?_) fun x y ↦ ?_
  · simpa only [h, toBoundedContinuousFunction_apply] using
      F.toBoundedContinuousFunction.norm_coe_le_norm (ι x)
  · have hed := hedist x y
    simpa only [h] using (F.holderWith (ι x) (ι y)).trans (by gcongr)

section ofHolderOnWith

/-- Promote an `α`-Hölder map (`0 < α`) on a bounded set `s : Set X` to an element of
`HolderSpace α s Y`; such a map is bounded on `s`. -/
def ofHolderOnWith (hα : 0 < α) {s : Set X} (hs : Bornology.IsBounded s) {K : ℝ≥0} {f : X → Y}
    (hf : HolderOnWith K α f s) : HolderSpace α s Y :=
  ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (s.domRestrict f)
      ((hf.continuousOn hα).domRestrict) _ fun x ↦
        (hf.isBounded_image hs).exists_norm_le.choose_spec _ (Set.mem_image_of_mem f x.property))
    (HolderWith.memHolder (C := K) (HolderWith.restrict_iff.2 hf))

@[simp]
theorem ofHolderOnWith_apply (hα : 0 < α) {s : Set X} (hs : Bornology.IsBounded s) {K : ℝ≥0}
    {f : X → Y} (hf : HolderOnWith K α f s) (x : s) :
    ofHolderOnWith hα hs hf x = f x := (rfl)

/-- The inclusion `x ↦ x` of a bounded set `s` of a normed space, as an element of
`HolderSpace α s Y` for `0 < α ≤ 1`. -/
def subtypeVal (hα₀ : 0 < α) (hα : α ≤ 1) {s : Set Y} (hs : Bornology.IsBounded s) :
    HolderSpace α s Y :=
  ofHolderOnWith hα₀ hs (HolderOnWith.exists_holderOnWith_of_le
    ⟨1, holderWith_id.holderOnWith s⟩ hα hs).choose_spec

@[simp]
theorem subtypeVal_apply (hα₀ : 0 < α) (hα : α ≤ 1) {s : Set Y} (hs : Bornology.IsBounded s)
    (x : s) : subtypeVal hα₀ hα hs x = x :=
  ofHolderOnWith_apply hα₀ hs _ x

/-- If `f` is bounded in norm by `M` (`0 ≤ M`) and `α`-Hölder with constant `K` on a bounded set
`s`, then `‖ofHolderOnWith hα hs hf‖ ≤ M + K`. -/
theorem norm_ofHolderOnWith_le (hα : 0 < α) {s : Set X} (hs : Bornology.IsBounded s) {M : ℝ}
    {K : ℝ≥0} {f : X → Y} (hM0 : 0 ≤ M) (hM : ∀ x ∈ s, ‖f x‖ ≤ M) (hf : HolderOnWith K α f s) :
    ‖ofHolderOnWith hα hs hf‖ ≤ M + K :=
  norm_le_of_norm_le_of_holderWith hM0 (fun x ↦ by simpa using hM x x.property) fun x y ↦ by
    simpa [Subtype.edist_eq] using hf x x.property y y.property

/-- A map that is `α`-Hölder with constant `K` (`0 < α`) and bounded in norm by `M` on a set `s`,
with complete values, agrees on `s` with an element of the Hölder space of the closure of `s` of
norm at most `M + K`. Unlike `ofHolderOnWith`, the set `s` need not be bounded. -/
theorem exists_apply_eq_and_norm_le_of_holderOnWith [CompleteSpace Y] (hα : 0 < α) {s : Set X}
    {M : ℝ} {K : ℝ≥0} {f : X → Y} (hM0 : 0 ≤ M) (hM : ∀ x ∈ s, ‖f x‖ ≤ M)
    (hf : HolderOnWith K α f s) :
    ∃ g : HolderSpace α (closure s) Y,
      (∀ x (hx : x ∈ s), g ⟨x, subset_closure hx⟩ = f x) ∧ ‖g‖ ≤ M + K := by
  obtain ⟨g₁, hg₁, hg₁K⟩ := hf.exists_eqOn_holderOnWith_closure hα
  -- The bound passes from `s` to its closure by continuity.
  have hM₁ : ∀ x ∈ closure s, ‖g₁ x‖ ≤ M := fun x hx ↦
    le_on_closure (fun y hy ↦ (hg₁ hy).symm ▸ hM y hy) (hg₁K.continuousOn hα).norm
      continuousOn_const hx
  have hcont : Continuous fun x : closure s ↦ g₁ x :=
    (hg₁K.continuousOn hα).comp_continuous continuous_subtypeVal Subtype.prop
  let g := ofBoundedContinuousFunction (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : closure s ↦ g₁ x) hcont M fun x ↦ hM₁ x x.property)
    (HolderWith.restrict_iff.2 hg₁K).memHolder
  have hg : ∀ x : closure s, g x = g₁ x := fun x ↦
    (ofBoundedContinuousFunction_apply _ _ x).trans (by simp)
  refine ⟨g, fun x hx ↦ (hg _).trans (hg₁ hx), norm_le_of_norm_le_of_holderWith hM0
    (fun x ↦ (hg x).symm ▸ hM₁ x x.property) ?_⟩
  rw [show ⇑g = fun x : closure s ↦ g₁ x from funext hg]
  exact HolderWith.restrict_iff.2 hg₁K

end ofHolderOnWith

end HolderSpace

/-- Bounded Hölder functions vanishing off a prescribed set, as a normed subspace of the
native supremum-plus-Hölder space. The domain, codomain and support set are arbitrary. -/
def supportedHolderSubmodule {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (α : ℝ≥0) (s : Set X) : Submodule ℝ (HolderSpace α X Y) where
  carrier := {f | ∀ z ∉ s, f z = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg z hz
    simp [hf z hz, hg z hz]
  smul_mem' := by
    intro a f hf z hz
    simp [hf z hz]

/-- Membership in the fixed-support Hölder subspace is vanishing off the support set. -/
@[simp]
theorem mem_supportedHolderSubmodule_iff {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0} {s : Set X}
    {f : HolderSpace α X Y} :
    f ∈ supportedHolderSubmodule α s ↔ ∀ z ∉ s, f z = 0 := Iff.rfl

/-- A bounded Hölder function in the fixed-support submodule is supported in that set. -/
theorem support_subset_of_mem_supportedHolderSubmodule {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0} {s : Set X}
    {f : HolderSpace α X Y} (hf : f ∈ supportedHolderSubmodule α s) : Function.support f ⊆ s :=
  Function.support_subset_iff'.2 hf

/-- A bounded Hölder function in the fixed-support submodule of a compact set has compact
support. -/
theorem hasCompactSupport_of_mem_supportedHolderSubmodule {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0} {s : Set X} (hs : IsCompact s)
    {f : HolderSpace α X Y} (hf : f ∈ supportedHolderSubmodule α s) : HasCompactSupport f :=
  HasCompactSupport.intro hs hf

/-- The fixed-support Hölder subspace is closed, as an intersection of kernels of evaluations. -/
theorem isClosed_supportedHolderSubmodule {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (α : ℝ≥0) (s : Set X) :
    IsClosed (supportedHolderSubmodule (Y := Y) α s : Set (HolderSpace α X Y)) := by
  have h : (supportedHolderSubmodule (Y := Y) α s : Set (HolderSpace α X Y)) =
      ⋂ z ∈ sᶜ, (HolderSpace.evalCLM (α := α) (Y := Y) z) ⁻¹' {0} := by
    ext f
    simp [HolderSpace.evalCLM_apply]
  rw [h]
  exact isClosed_biInter fun z _ ↦ isClosed_singleton.preimage (ContinuousLinearMap.continuous _)

/-- The fixed-support Hölder subspace is a Banach space when the codomain is. -/
instance {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (α : ℝ≥0) (s : Set X) : CompleteSpace (supportedHolderSubmodule (Y := Y) α s) :=
  (isClosed_supportedHolderSubmodule α s).completeSpace_coe

end TauCeti
