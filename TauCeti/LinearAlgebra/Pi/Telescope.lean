/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.LinearAlgebra.Pi

/-!
# Weighted shifts and telescope maps of sequences

Let `a` be a sequence of elements of a commutative semiring `R` and `M` an `R`-module. The weighted
shift `TauCeti.weightedShift M a` is the endomorphism `(xₖ) ↦ (aₖ • xₖ₊₁)` of the module `ℕ → M`
of sequences in `M`; its `n`-th power multiplies `xₖ₊ₙ` by the product `aₖ ⋯ aₖ₊ₙ₋₁`
(`TauCeti.weightedShift_pow_apply`). When `M` is an additive group, the telescope map
`TauCeti.seqTelescope M a = 1 - weightedShift M a` sends `(xₖ)` to `(xₖ - aₖ • xₖ₊₁)`. It is the
shift map of the tower `M ←a₀ M ←a₁ M ← ⋯`, whose transition `Mₖ₊₁ → Mₖ` is multiplication by
`aₖ`: its kernel is the module of families with `xₖ = aₖ • xₖ₊₁` for all `k`, the limit of the
tower, and its cokernel is `lim¹` of the tower. Through the telescope presentation of a sequential
colimit `R →a₀ R →a₁ R → ⋯`, these maps compute `Hom` and `Ext` out of localizations at countably
generated multiplicative sets, such as the localization of `R[q]` at all `q ^ m - 1`.

If the telescope map is injective and every `aₖ` acts surjectively, then `M = 0`
(`TauCeti.subsingleton_of_injective_seqTelescope`): this is Nakayama's lemma for the tower.

If the telescope map of a constant sequence `f` is bijective on `M`, then `1 - f • W` is bijective
for every endomorphism `W` of `M` (`Function.Bijective.one_sub_smul`): the telescope map sends the
orbit `n ↦ Wⁿ x` to the orbit of `(1 - f • W) x`.

## Main definitions

* `TauCeti.weightedShift M a`: the map `(xₖ) ↦ (aₖ • xₖ₊₁)` on `ℕ → M`.
* `TauCeti.seqTelescope M a`: the map `(xₖ) ↦ (xₖ - aₖ • xₖ₊₁)` on `ℕ → M`.

## Main results

* `TauCeti.weightedShift_pow_apply`: the powers of a weighted shift.
* `TauCeti.bijective_seqTelescope_iff_of_linearEquiv`: bijectivity of the telescope map is
  invariant under linear equivalences.
* `TauCeti.subsingleton_of_injective_seqTelescope`: a module with injective telescope map on which
  every `aₖ` acts surjectively is zero.
* `Function.Bijective.one_sub_smul`: if the telescope map of the constant sequence `f` is bijective
  on `M`, then `1 - f • W` is bijective for every `W : Module.End R M`.

## References

* `src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean`
  (`New.Variety.IsCompleteTorsionFree.bijective_one_sub_smul`) in
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207>,
  Apache 2.0, Copyright 2026 Anthropic, PBC. The proof of `Function.Bijective.one_sub_smul` is
  adapted from this lemma, with the telescope map in place of derived completeness.
-/

public section

open Finset Function

namespace TauCeti

variable {R : Type*} [CommSemiring R]

section WeightedShift

variable {M : Type*} [AddCommMonoid M] [Module R M]

variable (M) in
/-- The weighted shift `(xₖ) ↦ (aₖ • xₖ₊₁)` of a sequence `a` of scalars, on sequences in `M`. -/
def weightedShift (a : ℕ → R) : Module.End R (ℕ → M) :=
  LinearMap.pi fun k ↦ a k • LinearMap.proj (k + 1)

/-- The `k`-th term of the weighted shift of `x` is `aₖ • xₖ₊₁`. -/
@[simp]
theorem weightedShift_apply (a : ℕ → R) (x : ℕ → M) (k : ℕ) :
    weightedShift M a x k = a k • x (k + 1) :=
  (rfl)

/-- The `n`-th power of the weighted shift by `a` multiplies `xₖ₊ₙ` by the product of the `n`
terms of `a` from `aₖ` on. -/
theorem weightedShift_pow_apply (a : ℕ → R) (n : ℕ) (x : ℕ → M) (k : ℕ) :
    (weightedShift M a ^ n) x k = (∏ j ∈ Ico k (k + n), a j) • x (k + n) := by
  induction n generalizing x k with
  | zero => simp
  | succ n ih =>
    simp [pow_succ, mul_apply_eq_comp, ih, smul_smul, ← Nat.add_assoc,
      prod_Ico_succ_top (Nat.le_add_right k n)]

end WeightedShift

section SeqTelescope

variable {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N]

variable (M) in
/-- The telescope map `(xₖ) ↦ (xₖ - aₖ • xₖ₊₁)` of a sequence `a` of scalars, on sequences in `M`.
It is the shift map of the tower `M ←a₀ M ←a₁ M ← ⋯`, whose transition `Mₖ₊₁ → Mₖ` is
multiplication by `aₖ`, so its kernel and cokernel are the `lim` and `lim¹` of this tower. -/
def seqTelescope (a : ℕ → R) : (ℕ → M) →ₗ[R] (ℕ → M) :=
  LinearMap.id - weightedShift M a

/-- The `k`-th term of the telescope of `x` is `xₖ - aₖ • xₖ₊₁`. -/
@[simp]
theorem seqTelescope_apply (a : ℕ → R) (x : ℕ → M) (k : ℕ) :
    seqTelescope M a x k = x k - a k • x (k + 1) :=
  (rfl)

/-- The telescope map is one minus the weighted shift. -/
theorem seqTelescope_eq_one_sub (a : ℕ → R) : seqTelescope M a = 1 - weightedShift M a :=
  (rfl)

/-- The telescope map of a sequence of scalars commutes with a linear map applied termwise. -/
theorem compLeft_comp_seqTelescope (a : ℕ → R) (g : M →ₗ[R] N) :
    g.compLeft ℕ ∘ₗ seqTelescope M a = seqTelescope N a ∘ₗ g.compLeft ℕ := by
  ext x k
  simp

/-- The telescope map of a sequence of scalars is bijective on `M` if and only if it is bijective
on a module linearly equivalent to `M`. -/
theorem bijective_seqTelescope_iff_of_linearEquiv (e : M ≃ₗ[R] N) (a : ℕ → R) :
    Bijective (seqTelescope M a) ↔ Bijective (seqTelescope N a) := by
  have he : Bijective (e.toLinearMap.compLeft ℕ) :=
    ⟨e.injective.comp_left, e.surjective.comp_left⟩
  rw [← Bijective.of_comp_iff' he, ← LinearMap.coe_comp, compLeft_comp_seqTelescope,
    LinearMap.coe_comp, Bijective.of_comp_iff _ he]

/-- **Nakayama's lemma for telescopes.** If the telescope map of `a` is injective on `M` and every
`aₖ` acts surjectively on `M`, then `M = 0`. -/
theorem subsingleton_of_injective_seqTelescope {a : ℕ → R} (h : Injective (seqTelescope M a))
    (ha : ∀ k, Surjective fun y : M ↦ a k • y) : Subsingleton M := by
  choose s hs using ha
  refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  -- Lift `y` step by step along multiplication by `aₖ` to a family `(xₖ)` with `x₀ = y` and
  -- `xₖ = aₖ • xₖ₊₁`, which the telescope map sends to zero.
  let x : ℕ → M := fun k ↦ Nat.rec (motive := fun _ ↦ M) y (fun k z ↦ s k z) k
  have hx : seqTelescope M a x = seqTelescope M a 0 := by
    ext k
    simp [x, hs]
  exact congrFun (h hx) 0

/-- **Neumann invertibility from a bijective telescope.** If the telescope map
`(xₖ) ↦ (xₖ - f • xₖ₊₁)` is bijective on `M`, then `1 - f • W` is bijective for every `R`-linear
endomorphism `W` of `M`. -/
theorem _root_.Function.Bijective.one_sub_smul {f : R} (h : Bijective (seqTelescope M fun _ ↦ f))
    (W : Module.End R M) : Bijective (1 - f • W : Module.End R M) := by
  -- The telescope map sends the orbit `n ↦ Wⁿ x` to the orbit of `(1 - f • W) x`.
  have horbit (x : M) : seqTelescope M (fun _ ↦ f) (fun n ↦ (W ^ n) x) =
      fun n ↦ (W ^ n) ((1 - f • W) x) := funext fun n ↦ by
    simp [pow_succ]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · have h0 : (fun n ↦ (W ^ n) x) = 0 :=
      (map_eq_zero_iff _ h.1).1 <| by rw [horbit, hx]; ext; simp
    simpa using congrFun h0 0
  · -- Solve the telescope equation with right side the orbit of `y`; applying `1 - f • W`
    -- termwise to the solution gives a sequence with the same telescope as this orbit.
    obtain ⟨u, hu⟩ := h.2 fun n ↦ (W ^ n) y
    have hφu : (fun n ↦ (1 - f • W) (u n)) = fun n ↦ (W ^ n) y := h.1 <| funext fun n ↦ by
      calc seqTelescope M (fun _ ↦ f) (fun n ↦ (1 - f • W) (u n)) n
          = (1 - f • W) (seqTelescope M (fun _ ↦ f) u n) := by
            rw [seqTelescope_apply, seqTelescope_apply, map_sub, map_smul]
        _ = ((1 - f • W) * W ^ n) y := by rw [hu, mul_apply_eq_comp]
        _ = (W ^ n * (1 - f • W)) y := by
            rw [((Commute.one_left _).sub_left ((Commute.self_pow W n).smul_left f)).eq]
        _ = _ := (congrFun (horbit y) n).symm
    exact ⟨u 0, by simpa using congrFun hφu 0⟩

end SeqTelescope

end TauCeti
