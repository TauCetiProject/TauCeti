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
these properties. The left ideal is also preserved by `K`-linear endomorphisms which fix every
`K_y` and map `Eᵢ` and the powers of `Fᵢ` into the left ideals they generate, such as Kashiwara's
change of generators `Eᵢ ↦ Kᵢ⁻¹ Eᵢ`, `Fᵢ ↦ Fᵢ Kᵢ`.

## Main definitions and results

* `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.semilinearMap`: the map
  `x u_λ ↦ σ(x) u_λ`, for a ring endomorphism `σ` preserving the left ideal which defines `V(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.span_integrableRelations_le_comap`: a criterion for `σ` to
  preserve this ideal.
* `TauCeti.QuantizedEnvelopingAlgebra.span_integrableRelations_le_comap_of_map_k`: the same for a
  `K`-linear `σ` which fixes every `K_y` and maps `Eᵢ` and the powers of `Fᵢ` into the left ideals
  they generate.
* `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.semilinear_ext_of_f_smul`: a map of
  `V(λ)` which is semilinear over `K` is determined by its value on `u_λ` and by its behaviour
  under the `Fᵢ` on weight vectors.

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

/-- A ring endomorphism of `U` which maps each relation `K_y - q^⟨λ, y⟩` into the left ideal
defining `V(λ)`, and `Eᵢ` and the powers of `Fᵢ` into the left ideals they generate, preserves the
left ideal defining `V(λ)`. -/
private theorem span_integrableRelations_le_comap_of_forall
    (hk : ∀ y, σ (k D q y - algebraMap K U (q ^ D.pairing lam y)) ∈
      Submodule.span U (integrableRelations D q lam))
    (he : ∀ i, σ (e D q i) ∈ Submodule.span U {e D q i})
    (hf : ∀ i n, σ (f D q i ^ n) ∈ Submodule.span U {f D q i ^ n}) :
    Submodule.span U (integrableRelations D q lam) ≤
      (Submodule.span U (integrableRelations D q lam)).comap σ.toSemilinearMap := by
  refine Submodule.span_le.2 fun x hx => ?_
  rw [SetLike.mem_coe, Submodule.mem_comap, RingHom.toSemilinearMap_apply]
  have hle : Submodule.span U {x} ≤ Submodule.span U (integrableRelations D q lam) :=
    Submodule.span_mono (Set.singleton_subset_iff.2 hx)
  rcases mem_integrableRelations_iff.1 hx with ⟨y, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact hk y
  · exact hle (he i)
  · exact hle (hf i _)

/-- Let `σ` be a ring endomorphism of `U` which is semilinear along an endomorphism `τ` of `K` with
`τ q = q⁻¹`, and which inverts the `K_y`. If `σ` maps `Eᵢ` and the powers of `Fᵢ` into the left
ideals they generate, it preserves the left ideal which defines `V(λ)`. -/
theorem span_integrableRelations_le_comap {τ : K →+* K} (hτ : τ q = q⁻¹)
    (hc : ∀ c, σ (algebraMap K U c) = algebraMap K U (τ c)) (hk : ∀ y, σ (k D q y) = k D q (-y))
    (he : ∀ i, σ (e D q i) ∈ Submodule.span U {e D q i})
    (hf : ∀ i n, σ (f D q i ^ n) ∈ Submodule.span U {f D q i ^ n}) :
    Submodule.span U (integrableRelations D q lam) ≤
      (Submodule.span U (integrableRelations D q lam)).comap σ.toSemilinearMap :=
  span_integrableRelations_le_comap_of_forall (fun y => by
    simpa [hk, hc, hτ] using
      Submodule.subset_span (R := U) (k_sub_mem_integrableRelations D q lam (-y))) he hf

/-- A ring endomorphism `σ` of `U` which fixes the scalars and every `K_y`, and maps `Eᵢ` and the
powers of `Fᵢ` into the left ideals they generate, preserves the left ideal which defines `V(λ)`.
Kashiwara's change of generators `Eᵢ ↦ Kᵢ⁻¹ Eᵢ`, `Fᵢ ↦ Fᵢ Kᵢ` and its inverse have these
properties. -/
theorem span_integrableRelations_le_comap_of_map_k {σ : U →+* U}
    (hc : ∀ c, σ (algebraMap K U c) = algebraMap K U c) (hk : ∀ y, σ (k D q y) = k D q y)
    (he : ∀ i, σ (e D q i) ∈ Submodule.span U {e D q i})
    (hf : ∀ i n, σ (f D q i ^ n) ∈ Submodule.span U {f D q i ^ n}) :
    Submodule.span U (integrableRelations D q lam) ≤
      (Submodule.span U (integrableRelations D q lam)).comap σ.toSemilinearMap :=
  span_integrableRelations_le_comap_of_forall (fun y => by
    simpa [hk, hc] using
      Submodule.subset_span (R := U) (k_sub_mem_integrableRelations D q lam y)) he hf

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

/-- Two maps of `V(λ)`, semilinear along a ring homomorphism of the field, are equal if they agree
at `u_λ` and if, whenever they agree at a weight vector `w`, they agree at every `Fᵢ w`. -/
theorem semilinear_ext_of_f_smul {R N : Type*} [Semiring R] [AddCommMonoid N] [Module R N]
    {τ : K →+* R} {g g' : IrreducibleIntegrable D q lam →ₛₗ[τ] N}
    (hu : g (highestVector D q lam) = g' (highestVector D q lam))
    (hf : ∀ (i : ι) (mu : X), ∀ w ∈ weightSpace D q (IrreducibleIntegrable D q lam) mu,
      g w = g' w → g (f D q i • w) = g' (f D q i • w)) : g = g' := by
  refine LinearMap.ext_on_range span_list_prod_f_smul_highestVector_eq_top fun l => ?_
  induction l with
  | nil => simpa using hu
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, mul_smul]
    exact hf i _ _ (list_prod_f_smul_mem_weightSpace highestVector_mem_weightSpace l) ih

end IrreducibleIntegrable

end TauCeti.QuantizedEnvelopingAlgebra
