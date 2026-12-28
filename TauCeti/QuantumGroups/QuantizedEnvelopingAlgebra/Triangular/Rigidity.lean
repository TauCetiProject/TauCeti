/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.TensorPositivePiece
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.VanishingCriterion

/-!
# Rigidity in the positive half

Let `U = QuantizedEnvelopingAlgebra D q` over a field, with no `qᵢ² = 1`. An element of `U⁺_ν`,
`ν ≠ 0`, that commutes with every `Fᵢ` is zero, and an element of `U ⊗ U⁺_ν`, `ν ≠ 0`, that commutes
with every `1 ⊗ Fᵢ` is zero. For `q ≠ 0` the first statement is a case of
`positiveHalf_eq_zero_of_mul_f_sub`; for `q = 0` every `Eᵢ` is zero. The second statement follows
from the first because the commutators with the `Fᵢ` are linear maps.

This is the rigidity that determines the quasi-R-matrix.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.positiveHalf_eq_zero_of_forall_commute_f`: rigidity in `U⁺_ν`.
* `TauCeti.QuantizedEnvelopingAlgebra.eq_zero_of_forall_commute_one_tmul_f`: rigidity in
  `U ⊗ U⁺_ν`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.1.6 and the proof of Theorem 4.1.2.
-/

public section

open TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "ℋ" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)

variable (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1) {ν : ι →₀ ℕ} (hν : ν ≠ 0)
include hq2 hν

/-- **Rigidity in `U⁺_ν`.** If no `qᵢ² = 1`, then an element of `U⁺_ν`, `ν ≠ 0`, that commutes with
every `Fᵢ` is zero. -/
theorem positiveHalf_eq_zero_of_forall_commute_f
    {y : Half (cartanBraiding D q) (cartanBraiding_symm D q)} (hy : y ∈ ℋ ν)
    (h : ∀ i, Commute (positiveHalf D q y) (f D q i)) : positiveHalf D q y = 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · -- Every `Eᵢ` is zero, so `U⁺` acts on `1` through the augmentation, which is zero on `y`.
    simpa [halfAugmentation_eq_zero_of_mem _ _ hν hy] using
      positiveHalf_smul_of_forall_e_smul_eq_zero (D := D) (q := (0 : K))
        (m := (1 : QuantizedEnvelopingAlgebra D (0 : K))) (fun i => by simp) y
  · have hμ : Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν ≠ 0 :=
      (Finsupp.mapRange_eq_zero (f := (Nat.cast : ℕ → ℤ)) Nat.cast_injective Nat.cast_zero).not.mpr
        hν
    exact positiveHalf_eq_zero_of_mul_f_sub
      (fun i h0 => (isUnit_inv_pow_symmetrizer_sub_inv hq hq2 i).ne_zero (by rw [h0, inv_zero]))
      hμ (positiveHalf_mem_gradedPiece hy)
      fun i => ⟨0, by rw [(h i).eq, sub_self, map_zero, zero_mul]⟩

/-- **Rigidity in `U ⊗ U⁺_ν`.** If no `qᵢ² = 1`, then an element of `U ⊗ U⁺_ν`, `ν ≠ 0`, that
commutes with every `1 ⊗ Fᵢ` is zero. -/
theorem eq_zero_of_forall_commute_one_tmul_f {x : U ⊗[K] U} (hx : x ∈ tensorPositivePiece D q ν)
    (h : ∀ i, Commute (1 ⊗ₜ[K] f D q i) x) : x = 0 := by
  let g : ℋ ν →ₗ[K] U := (positiveHalf D q).toLinearMap ∘ₗ (ℋ ν).subtype
  -- The commutator with `Fᵢ`, and with `1 ⊗ Fᵢ`.
  let c (i : ι) : U →ₗ[K] U := LinearMap.mulRight K (f D q i) - LinearMap.mulLeft K (f D q i)
  have hc (i : ι) : (c i).lTensor U =
      LinearMap.mulRight K (1 ⊗ₜ[K] f D q i) - LinearMap.mulLeft K (1 ⊗ₜ[K] f D q i) := by
    simp only [c, LinearMap.lTensor_sub, LinearMap.mulRight_tmul, LinearMap.mulLeft_tmul,
      LinearMap.mulRight_one, LinearMap.mulLeft_one, ← LinearMap.lTensor_def]
  obtain ⟨t, ht⟩ : ∃ t, g.lTensor U t = x := mem_tensorPositivePiece_iff.1 hx
  -- `x` is the image of a tensor in `U ⊗ range g`, on which the maps `c i` separate points.
  have hg : (LinearMap.range g).subtype.lTensor U (g.rangeRestrict.lTensor U t) = x := by
    rw [← LinearMap.lTensor_comp_apply, LinearMap.subtype_comp_rangeRestrict, ht]
  suffices h0 : TensorProduct.comm K U (LinearMap.range g) (g.rangeRestrict.lTensor U t) = 0 by
    rw [← hg, (LinearEquiv.map_eq_zero_iff _).1 h0, map_zero]
  refine tensor_eq_zero_of_forall_rTensor_eq_zero
    (fun i => c i ∘ₗ (LinearMap.range g).subtype) ?_ _ fun i => ?_
  · rintro ⟨_, y, rfl⟩ hy
    exact Subtype.ext (positiveHalf_eq_zero_of_forall_commute_f hq2 hν y.property fun i =>
      sub_eq_zero.1 (by simpa [c, g] using hy i))
  · rw [LinearMap.rTensor_comm, LinearMap.lTensor_comp_apply, hg, hc]
    simp [(h i).eq]

end TauCeti.QuantizedEnvelopingAlgebra
