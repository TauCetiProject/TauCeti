/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
import TauCeti.LinearAlgebra.Dimension.RankNullity
import TauCeti.QuantumGroups.HalfAlgebra.Serre.Comparison
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Separation

/-!
# Weight multiplicities of `V(λ)` in low degree

Let `f` be Lusztig's algebra, graded by `Q⁺`, and let `V(λ)` be the integrable module of dominant
highest weight `λ`, for a generic parameter `q`. The kernel of `f → V(λ)`, `x ↦ x⁻ u_λ`, is
`∑ⱼ f θⱼ^(⟨λ, hⱼ⟩ + 1)`. In degree `γ` only the `j` with `γⱼ > ⟨λ, hⱼ⟩` contribute. So:

* `dim V(λ)_(λ - γ)` and the dimension of the part of degree `γ` of the kernel add up to `dim f_γ`;
* if `γⱼ ≤ ⟨λ, hⱼ⟩` for every `j`, then `dim V(λ)_(λ - γ) = dim f_γ`;
* if `γⱼ ≤ ⟨λ, hⱼ⟩` for every `j ≠ i`, and `γ = δ + (⟨λ, hᵢ⟩ + 1) αᵢ`, then
  `dim V(λ)_(λ - γ) + dim f_δ = dim f_γ`.

The last statement uses that right multiplication by a power of `θᵢ` on `f` is injective
(`TauCeti.mul_halfGenerator_pow_injective`).

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.finrank_weightSpace_irreducibleIntegrable_add_kernel`,
  `TauCeti.QuantizedEnvelopingAlgebra.finrank_weightSpace_irreducibleIntegrable_of_le`,
  `TauCeti.QuantizedEnvelopingAlgebra.finrank_weightSpace_irreducibleIntegrable_add`: the three
  statements above.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.5 and §38.1.
-/

public section

open Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)

local notation "𝒢" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)

local notation "θ" => halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q)

variable {lam mu : X} {γ : ι →₀ ℕ}

/-- **Weight multiplicities from the kernel of `f → V(λ)`**: for `λ` dominant, `dim V(λ)_(λ - γ)`
and the dimension of the part of degree `γ` of the kernel `∑ⱼ f θⱼ^(⟨λ, hⱼ⟩ + 1)` add up to
`dim f_γ`. -/
theorem finrank_weightSpace_irreducibleIntegrable_add_kernel (hq : IsGenericQuantumParameter q)
    (hlam : D.IsDominant lam) (h : mu + Finsupp.linearCombination ℕ D.root γ = lam) :
    finrank K (weightSpace D q (IrreducibleIntegrable D q lam) mu) +
      finrank K ↥(𝒢 γ ⊓ (integrableKernel D q lam).restrictScalars K) = finrank K (𝒢 γ) := by
  have hker : LinearMap.ker (negativeHalfSmul (highestVector D q lam)) =
      (integrableKernel D q lam).restrictScalars K := by
    ext x
    rw [LinearMap.mem_ker, negativeHalfSmul_apply, Submodule.restrictScalars_mem,
      negativeHalf_smul_highestVector_eq_zero_iff hq.ne_zero hlam]
  rw [weightSpace_eq_map_negativeHalfSmul hq highestVector_mem_weightSpace e_smul_highestVector
    span_highestVector h, ← hker, LinearMap.finrank_map_add_finrank_inf_ker]

/-- **The stable range**: `dim V(λ)_(λ - γ) = dim f_γ` when `γⱼ ≤ ⟨λ, hⱼ⟩` for every `j`. -/
theorem finrank_weightSpace_irreducibleIntegrable_of_le (hq : IsGenericQuantumParameter q)
    (hγ : ∀ j, (γ j : ℤ) ≤ D.coweight lam j)
    (h : mu + Finsupp.linearCombination ℕ D.root γ = lam) :
    finrank K (weightSpace D q (IrreducibleIntegrable D q lam) mu) = finrank K (𝒢 γ) := by
  have hlam : D.IsDominant lam := D.isDominant_iff.mpr fun j => (Nat.cast_nonneg _).trans (hγ j)
  have hker : 𝒢 γ ⊓ (integrableKernel D q lam).restrictScalars K = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    obtain ⟨hx, hx0⟩ := Submodule.mem_inf.mp hx
    rw [← DirectSum.decompose_of_mem_same 𝒢 hx]
    exact decompose_eq_zero_of_mem_integrableKernel hx0 fun j => by have := hγ j; omega
  rw [← finrank_weightSpace_irreducibleIntegrable_add_kernel hq hlam h, hker, finrank_bot, add_zero]

/-- **One simple root beyond the stable range**: if `γⱼ ≤ ⟨λ, hⱼ⟩` for every `j ≠ i` and
`γ = δ + (⟨λ, hᵢ⟩ + 1) αᵢ`, then `dim V(λ)_(λ - γ) + dim f_δ = dim f_γ`. -/
theorem finrank_weightSpace_irreducibleIntegrable_add (hq : IsGenericQuantumParameter q)
    (hlam : D.IsDominant lam) {i : ι} (hγ : ∀ j ≠ i, (γ j : ℤ) ≤ D.coweight lam j) {δ : ι →₀ ℕ}
    (hδ : δ + Finsupp.single i ((D.coweight lam i).toNat + 1) = γ)
    (h : mu + Finsupp.linearCombination ℕ D.root γ = lam) :
    finrank K (weightSpace D q (IrreducibleIntegrable D q lam) mu) + finrank K (𝒢 δ) =
      finrank K (𝒢 γ) := by
  let r : H →ₗ[K] H := LinearMap.mulRight K (θ i ^ ((D.coweight lam i).toNat + 1))
  have hr : Function.Injective r := by
    simpa only [r, Function.Injective, LinearMap.mulRight_apply] using
      mul_halfGenerator_pow_injective D q hq i ((D.coweight lam i).toNat + 1)
  have hker : 𝒢 γ ⊓ (integrableKernel D q lam).restrictScalars K = (𝒢 δ).map r := by
    refine le_antisymm (fun x hx => ?_) (Submodule.map_le_iff_le_comap.mpr fun y hy => ?_)
    · obtain ⟨hx, hx0⟩ := Submodule.mem_inf.mp hx
      rw [← DirectSum.decompose_of_mem_same 𝒢 hx]
      refine decompose_mem_of_mem_integrableKernel (fun j ε hε y hy => ?_) hx0
      obtain rfl | hji := eq_or_ne j i
      · obtain rfl := add_right_cancel (hε.trans hδ.symm)
        exact Submodule.mem_map_of_mem hy
      · have h1 := DFunLike.congr_fun hε j
        rw [add_apply, Finsupp.single_eq_same] at h1
        have h2 := hγ j hji
        omega
    · have hmem := SetLike.mul_mem_graded hy (halfGenerator_pow_mem_halfGradedPiece
        (cartanBraiding D q) (cartanBraiding_symm D q) i ((D.coweight lam i).toNat + 1))
      rw [hδ] at hmem
      rw [Submodule.mem_comap, LinearMap.mulRight_apply, Submodule.mem_inf]
      refine ⟨hmem, ?_⟩
      exact Submodule.smul_mem _ y (halfGenerator_pow_mem_integrableKernel D q lam i)
  rw [← finrank_weightSpace_irreducibleIntegrable_add_kernel hq hlam h, hker,
    (Submodule.equivMapOfInjective r hr (𝒢 δ)).finrank_eq]

end TauCeti.QuantizedEnvelopingAlgebra
