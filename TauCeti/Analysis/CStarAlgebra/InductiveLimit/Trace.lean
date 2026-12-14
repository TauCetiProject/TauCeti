/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.InductiveLimit.Basic
public import TauCeti.Analysis.CStarAlgebra.State.TraceKernel
import TauCeti.Analysis.CStarAlgebra.InductiveLimit.Ideal

/-!
# Positive functionals and traces on C⋆-inductive limits

Let `L = CStarInductiveLimit A f` be the C⋆-inductive limit of a directed system of C⋆-algebras
`A i`, with possibly noninjective connecting maps. A family of positive functionals
`τ i : A i → ℂ` that is compatible with the connecting maps and uniformly bounded in norm induces
a unique positive functional `τ` on `L` with `τ (of i a) = τ i a`
(`TauCeti.CStarInductiveLimit.liftPositiveFunctional`). This is how traces on approximately
finite-dimensional algebras, such as the normalised traces on towers of finite-dimensional
algebras, pass to the limit.

Traciality and the state condition pass to the limit by density and continuity: if every `τ i`
is a tracial state, so is `τ`. Faithfulness passes to the limit for traces. The trace kernel
`{x | τ (star x * x) = 0}` of a tracial positive functional is a closed two-sided ideal, and a
closed ideal of `L` is the closure of the union of the images of its preimages in the stages
(`TauCeti.CStarInductiveLimit.coe_eq_closure_iUnion_image_comap`). The preimage of the trace
kernel of `τ` in `A i` is the trace kernel of `τ i`, which is zero when `τ i` is faithful.
So the trace kernel of `τ` is zero.

## Main definitions

* `TauCeti.CStarInductiveLimit.liftPositiveFunctional`: the positive functional on the
  C⋆-inductive limit induced by a compatible, uniformly bounded family of positive functionals.

## Main statements

* `TauCeti.CStarInductiveLimit.liftPositiveFunctional_of`: it extends each `τ i`.
* `TauCeti.CStarInductiveLimit.eq_liftPositiveFunctional`: it is the only positive functional
  extending each `τ i`.
* `TauCeti.CStarInductiveLimit.liftPositiveFunctional_mul_comm`: it is tracial when every `τ i`
  is.
* `TauCeti.CStarInductiveLimit.isTracialState_liftPositiveFunctional`: it is a tracial state
  when every `τ i` is.
* `TauCeti.CStarInductiveLimit.isFaithfulTrace_liftPositiveFunctional`: it is faithful when
  every `τ i` is a faithful trace.

## References

* B. Blackadar, *Operator Algebras*, Encyclopaedia of Mathematical Sciences 122, Springer (2006),
  II.8.2.
* F. M. Goodman, P. de la Harpe and V. F. R. Jones, *Coxeter graphs and towers of algebras*,
  MSRI Publications 14, Springer, 1989, §2.6.
-/

public section

noncomputable section

open scoped ComplexOrder

namespace TauCeti

namespace CStarInductiveLimit

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {A : ι → Type*}
  [∀ i, NonUnitalCStarAlgebra (A i)] [∀ i, PartialOrder (A i)] [∀ i, StarOrderedRing (A i)]
  {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} {f : ∀ _ _ h, T h}
  [∀ i j (h : i ≤ j), FunLike (T h) (A i) (A j)]
  [∀ i j (h : i ≤ j), NonUnitalAlgHomClass (T h) ℂ (A i) (A j)]
  [∀ i j (h : i ≤ j), StarHomClass (T h) (A i) (A j)] [DirectedSystem A (f · · ·)]
  (τ : ∀ i, A i →P[ℂ] ℂ) (hτ : ∀ i j h a, τ j (f i j h a) = τ i a) {C : ℝ}
  (hC : ∀ i, ‖(τ i : A i →L[ℂ] ℂ)‖ ≤ C)

/-- The continuous linear map induced by a compatible family of positive functionals is
nonnegative on every `star y * y`. -/
private theorem liftCLM_star_mul_self_nonneg (y : CStarInductiveLimit A f) :
    0 ≤ liftCLM (fun i ↦ (τ i : A i →L[ℂ] ℂ)) hτ hC (star y * y) := by
  have hcont : Continuous fun y : CStarInductiveLimit A f ↦
      liftCLM (fun i ↦ (τ i : A i →L[ℂ] ℂ)) hτ hC (star y * y) :=
    (liftCLM _ hτ hC).continuous.comp (continuous_star.mul continuous_id)
  induction y using induction_on with
  | hp => exact isClosed_Ici.preimage hcont
  | ih i a =>
    rw [← map_star, ← map_mul, liftCLM_of]
    exact (τ i).map_nonneg (star_mul_self_nonneg a)

/-- A family of positive functionals `τ i` on the stages, compatible with the connecting maps and
with norms uniformly bounded by `C`, induces a positive functional on the C⋆-inductive limit. -/
def liftPositiveFunctional : CStarInductiveLimit A f →P[ℂ] ℂ :=
  .mk₀ (liftCLM (fun i ↦ (τ i : A i →L[ℂ] ℂ)) hτ hC) fun x hx ↦ by
    obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    exact liftCLM_star_mul_self_nonneg τ hτ hC y

/-- The underlying continuous linear map of `liftPositiveFunctional` is `liftCLM`. -/
@[simp]
theorem toContinuousLinearMap_liftPositiveFunctional :
    (liftPositiveFunctional τ hτ hC : CStarInductiveLimit A f →L[ℂ] ℂ) =
      liftCLM (fun i ↦ (τ i : A i →L[ℂ] ℂ)) hτ hC :=
  (rfl)

/-- The induced positive functional extends each `τ i`. -/
@[simp]
theorem liftPositiveFunctional_of (i : ι) (a : A i) :
    liftPositiveFunctional τ hτ hC (of A f i a) = τ i a :=
  liftCLM_of _ hτ hC i a

/-- The induced positive functional has norm at most the uniform bound `C`. -/
theorem norm_liftPositiveFunctional_le :
    ‖(liftPositiveFunctional τ hτ hC : CStarInductiveLimit A f →L[ℂ] ℂ)‖ ≤ C :=
  norm_liftCLM_le _ hτ hC

/-- **Uniqueness.** A positive functional on the C⋆-inductive limit that extends each `τ i` is
the induced positive functional. -/
theorem eq_liftPositiveFunctional (φ : CStarInductiveLimit A f →P[ℂ] ℂ)
    (hφ : ∀ i a, φ (of A f i a) = τ i a) : φ = liftPositiveFunctional τ hτ hC :=
  PositiveContinuousLinearMap.toContinuousLinearMap_injective <|
    continuousLinearMap_ext fun i a ↦ by
      simpa [PositiveContinuousLinearMap.coe_toContinuousLinearMap] using hφ i a

/-- Each `τ i` has norm at most that of the induced positive functional. -/
theorem norm_le_norm_liftPositiveFunctional (i : ι) :
    ‖(τ i : A i →L[ℂ] ℂ)‖ ≤
      ‖(liftPositiveFunctional τ hτ hC : CStarInductiveLimit A f →L[ℂ] ℂ)‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦ by
    rw [PositiveContinuousLinearMap.coe_toContinuousLinearMap, ← liftPositiveFunctional_of τ hτ hC,
      ← PositiveContinuousLinearMap.coe_toContinuousLinearMap]
    exact ((liftPositiveFunctional τ hτ hC : _ →L[ℂ] ℂ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le (of A f i) a)
        (norm_nonneg _))

/-- The induced positive functional is tracial when every `τ i` is. -/
theorem liftPositiveFunctional_mul_comm (hτc : ∀ i (a b : A i), τ i (a * b) = τ i (b * a))
    (x y : CStarInductiveLimit A f) :
    liftPositiveFunctional τ hτ hC (x * y) = liftPositiveFunctional τ hτ hC (y * x) := by
  induction x, y using induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih k a b => simp only [← map_mul, liftPositiveFunctional_of, hτc]

/-- **Tracial states pass to the limit.** If every `τ i` is a tracial state, then the induced
positive functional is a tracial state. -/
theorem isTracialState_liftPositiveFunctional (hτs : ∀ i, (τ i).IsTracialState) :
    (liftPositiveFunctional τ hτ hC).IsTracialState := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine PositiveContinuousLinearMap.isTracialState_iff.mpr
    ⟨le_antisymm ?_ ?_, liftPositiveFunctional_mul_comm τ hτ hC fun i ↦ (hτs i).map_mul_comm⟩
  · -- the functional does not depend on the bound, and every `τ i` has norm one
    have h1 (i : ι) : ‖(τ i : A i →L[ℂ] ℂ)‖ ≤ 1 := (hτs i).norm_eq_one.le
    rw [eq_liftPositiveFunctional τ hτ h1 _ (liftPositiveFunctional_of τ hτ hC)]
    exact norm_liftPositiveFunctional_le τ hτ h1
  · exact (hτs i).norm_eq_one ▸ norm_le_norm_liftPositiveFunctional τ hτ hC i

/-- **Faithful traces pass to the limit.** If every `τ i` is tracial and faithful, then so is the
induced positive functional. The connecting maps need not be injective. -/
theorem isFaithfulTrace_liftPositiveFunctional
    (hτc : ∀ i (a b : A i), τ i (a * b) = τ i (b * a)) (hτf : ∀ i, (τ i).IsFaithfulTrace) :
    (liftPositiveFunctional τ hτ hC).IsFaithfulTrace := by
  set L := liftPositiveFunctional τ hτ hC
  have hL := liftPositiveFunctional_mul_comm τ hτ hC hτc
  rw [PositiveContinuousLinearMap.isFaithfulTrace_iff_traceKernel_eq_bot hL, eq_bot_iff]
  intro x hx
  -- the trace kernel is the closure of the images of its preimages, which are all zero
  have hzero (i : ι) : of A f i '' ((L.traceKernel hL).comap (of A f i) : Set (A i)) ⊆ {0} := by
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap, L.mem_traceKernel_iff hL, ← map_star,
      ← map_mul, liftPositiveFunctional_of] at ha
    rw [(hτf i).eq_zero_of_map_star_mul_self_eq_zero ha, map_zero, Set.mem_singleton_iff]
  have hmem : x ∈ (L.traceKernel hL : Set (CStarInductiveLimit A f)) := hx
  rw [coe_eq_closure_iUnion_image_comap _ (L.isClosed_traceKernel hL)] at hmem
  rw [TwoSidedIdeal.mem_bot]
  simpa using closure_mono (Set.iUnion_subset hzero) hmem

end CStarInductiveLimit

end TauCeti
