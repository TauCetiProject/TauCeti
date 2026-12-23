/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable

/-!
# Semilinear maps of `V(λ)` from ring endomorphisms of `U`

Let `U = QuantizedEnvelopingAlgebra D q` over a field `K`, and let `V(λ)` be the highest-weight
module with highest vector `u_λ`. Let `τ` be an endomorphism of `K` with `τ q = q⁻¹`, and let `σ` be
a `τ`-semilinear ring endomorphism of `U` with `σ(K_y) = K_(-y)` which maps `Eᵢ` and `Fᵢⁿ` into the
left ideals they generate. This file proves that `x u_λ ↦ σ(x) u_λ` is a well-defined map of `V(λ)`.
It is determined by its value on `u_λ` (`IrreducibleIntegrable.hom_ext`), and it preserves every
weight space (`map_mem_weightSpace_of_semilinear`). Lusztig's and Kashiwara's bar maps of `U` have
these properties.

## Main definitions and results

* `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.semilinearMap`: the map
  `x u_λ ↦ σ(x) u_λ`, for a ring endomorphism `σ` preserving the left ideal which defines `V(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.span_integrableRelations_le_comap`: a criterion for `σ` to
  preserve this ideal.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), (4.2.2).
-/

public section

noncomputable section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {lam : X}

local notation "U" => QuantizedEnvelopingAlgebra D q

variable {σ : QuantizedEnvelopingAlgebra D q →+* QuantizedEnvelopingAlgebra D q}

/-- Let `σ` be a ring endomorphism of `U` which is semilinear along an endomorphism `τ` of `K` with
`τ q = q⁻¹`, and which inverts the `K_y`. If `σ` maps `Eᵢ` and the powers of `Fᵢ` into the left
ideals they generate, it preserves the left ideal which defines `V(λ)`. -/
theorem span_integrableRelations_le_comap {τ : K →+* K} (hτ : τ q = q⁻¹)
    (hc : ∀ c, σ (algebraMap K U c) = algebraMap K U (τ c)) (hk : ∀ y, σ (k D q y) = k D q (-y))
    (he : ∀ i, σ (e D q i) ∈ Submodule.span U {e D q i})
    (hf : ∀ i n, σ (f D q i ^ n) ∈ Submodule.span U {f D q i ^ n}) :
    Submodule.span U (integrableRelations D q lam) ≤
      (Submodule.span U (integrableRelations D q lam)).comap σ.toSemilinearMap := by
  refine Submodule.span_le.2 fun x hx => ?_
  rw [SetLike.mem_coe, Submodule.mem_comap, RingHom.toSemilinearMap_apply]
  have hle : Submodule.span U {x} ≤ Submodule.span U (integrableRelations D q lam) :=
    Submodule.span_mono (Set.singleton_subset_iff.2 hx)
  rcases mem_integrableRelations_iff.1 hx with ⟨y, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simpa [hk, hc, hτ] using
      Submodule.subset_span (R := U) (k_sub_mem_integrableRelations D q lam (-y))
  · exact hle (he i)
  · exact hle (hf i _)

namespace IrreducibleIntegrable

/-- The map `x u_λ ↦ σ(x) u_λ` of `V(λ)`, for a ring endomorphism `σ` of `U` which preserves the
left ideal defining `V(λ)`. It is semilinear along `σ`. -/
def semilinearMap (h : Submodule.span U (integrableRelations D q lam) ≤
      (Submodule.span U (integrableRelations D q lam)).comap σ.toSemilinearMap) :
    IrreducibleIntegrable D q lam →ₛₗ[σ] IrreducibleIntegrable D q lam :=
  Submodule.mapQ _ _ σ.toSemilinearMap h

variable (h : Submodule.span (QuantizedEnvelopingAlgebra D q) (integrableRelations D q lam) ≤
  (Submodule.span (QuantizedEnvelopingAlgebra D q) (integrableRelations D q lam)).comap
    σ.toSemilinearMap)

@[simp]
theorem semilinearMap_highestVector :
    semilinearMap h (highestVector D q lam) = highestVector D q lam := by
  have h1 : σ.toSemilinearMap 1 = 1 := by simp
  rw [highestVector_def, semilinearMap, Submodule.mapQ_apply, h1]

theorem semilinearMap_smul_highestVector (x : U) :
    semilinearMap h (x • highestVector D q lam) = σ x • highestVector D q lam := by
  rw [LinearMap.map_smulₛₗ, semilinearMap_highestVector]

/-- If `σ` is an involution, so is the map of `V(λ)`. -/
theorem semilinearMap_semilinearMap (hσ : Function.Involutive σ)
    (w : IrreducibleIntegrable D q lam) : semilinearMap h (semilinearMap h w) = w := by
  obtain ⟨x, rfl⟩ := exists_smul_highestVector_eq w
  rw [semilinearMap_smul_highestVector, semilinearMap_smul_highestVector, hσ]

end IrreducibleIntegrable

end TauCeti.QuantizedEnvelopingAlgebra
