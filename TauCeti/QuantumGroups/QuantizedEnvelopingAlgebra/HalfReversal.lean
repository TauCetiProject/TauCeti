/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Reversal
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Basic

/-!
# The reversal and the Chevalley involution on the two halves

The anti-involution `reverse` of `U = QuantizedEnvelopingAlgebra D q` restricts on `U⁺` and on `U⁻`
to the reversal `halfReverse` of Lusztig's half algebra. So it preserves both halves, while the
Chevalley involution exchanges them.

## Main results

* `reverse_positiveHalf`, `reverse_negativeHalf`: the restrictions of `reverse` to the halves.
* `reverse_mem_range_positiveHalf_iff`, `reverse_mem_range_negativeHalf_iff`,
  `chevalleyInvolution_mem_range_negativeHalf_iff`,
  `chevalleyInvolution_mem_range_positiveHalf_iff`: the action on membership in the halves.
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "χ" => cartanBraiding D q
local notation "hχ" => cartanBraiding_symm D q
local notation "H" => Half χ hχ
local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "θ" => halfGenerator χ hχ

/-- If `reverse` fixes the images of the generators under `φ : f → U`, then `φ` intertwines the two
reversals. -/
private theorem reverse_algHom_apply {φ : H →ₐ[K] U}
    (hφ : ∀ j, reverse D q (φ (θ j)) = φ (θ j)) (x : H) :
    reverse D q (φ x) = φ (halfReverse χ hχ x) := by
  have h : (reverseOpEquiv D q : U →ₐ[K] Uᵐᵒᵖ).comp φ =
      (AlgHom.op φ).comp (halfReverseOpHom χ hχ) :=
    half_algHom_ext_generators χ hχ fun j => by
      simpa [reverse_apply] using congrArg op (hφ j)
  simpa [reverse_apply] using congrArg unop (DFunLike.congr_fun h x)

private theorem reverse_mem_range_iff {φ : H →ₐ[K] U}
    (hφ : ∀ x, reverse D q (φ x) = φ (halfReverse χ hχ x)) {u : U} :
    reverse D q u ∈ φ.range ↔ u ∈ φ.range := by
  have h (u : U) (hu : u ∈ φ.range) : reverse D q u ∈ φ.range := by
    obtain ⟨x, rfl⟩ := hu
    exact ⟨halfReverse χ hχ x, (hφ x).symm⟩
  exact ⟨fun hu => by simpa using h _ hu, h u⟩

/-- The anti-involution `reverse` of `U` restricts to the reversal of the half algebra on `U⁺`. -/
@[simp]
theorem reverse_positiveHalf (x : H) :
    reverse D q (positiveHalf D q x) = positiveHalf D q (halfReverse χ hχ x) :=
  reverse_algHom_apply (by simp) x

/-- The anti-involution `reverse` of `U` restricts to the reversal of the half algebra on `U⁻`. -/
@[simp]
theorem reverse_negativeHalf (x : H) :
    reverse D q (negativeHalf D q x) = negativeHalf D q (halfReverse χ hχ x) :=
  reverse_algHom_apply (by simp) x

/-- The anti-involution `reverse` preserves `U⁺`. -/
@[simp]
theorem reverse_mem_range_positiveHalf_iff {u : U} :
    reverse D q u ∈ (positiveHalf D q).range ↔ u ∈ (positiveHalf D q).range :=
  reverse_mem_range_iff reverse_positiveHalf

/-- The anti-involution `reverse` preserves `U⁻`. -/
@[simp]
theorem reverse_mem_range_negativeHalf_iff {u : U} :
    reverse D q u ∈ (negativeHalf D q).range ↔ u ∈ (negativeHalf D q).range :=
  reverse_mem_range_iff reverse_negativeHalf

/-- The Chevalley involution carries `u` into `U⁻` if and only if `u ∈ U⁺`. -/
@[simp]
theorem chevalleyInvolution_mem_range_negativeHalf_iff {u : U} :
    chevalleyInvolution D q u ∈ (negativeHalf D q).range ↔ u ∈ (positiveHalf D q).range := by
  simp only [AlgHom.mem_range]
  refine exists_congr fun x => ?_
  rw [← chevalleyInvolution_positiveHalf, (chevalleyInvolution D q).injective.eq_iff]

/-- The Chevalley involution carries `u` into `U⁺` if and only if `u ∈ U⁻`. -/
@[simp]
theorem chevalleyInvolution_mem_range_positiveHalf_iff {u : U} :
    chevalleyInvolution D q u ∈ (positiveHalf D q).range ↔ u ∈ (negativeHalf D q).range := by
  simp only [AlgHom.mem_range]
  refine exists_congr fun x => ?_
  rw [← chevalleyInvolution_negativeHalf, (chevalleyInvolution D q).injective.eq_iff]

end TauCeti.QuantizedEnvelopingAlgebra
