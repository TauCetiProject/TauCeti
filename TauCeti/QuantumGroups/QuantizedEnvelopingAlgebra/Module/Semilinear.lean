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
module with highest vector `u_λ`. A ring endomorphism `σ` of `U` preserving the defining left
ideal of `V(λ)` induces the map `x u_λ ↦ σ(x) u_λ`. We give a criterion in terms of the
generators of the ideal and specialize it both to algebra endomorphisms fixing the torus and
to semilinear endomorphisms inverting the torus and sending `q` to `q⁻¹`, such as Lusztig's
and Kashiwara's bar maps.

## Main definitions and results

* `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.semilinearMap`: the map
  `x u_λ ↦ σ(x) u_λ`, for a ring endomorphism `σ` preserving the left ideal which defines `V(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.span_integrableRelations_le_comap_of_generators`: a criterion
  for preserving this ideal.
* `TauCeti.QuantizedEnvelopingAlgebra.span_integrableRelations_le_comap` and
  `AlgHom.span_integrableRelations_le_comap_of_fix_torus`: the criteria
  for the torus-inverting and torus-fixing cases.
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

/-- A ring endomorphism preserves the defining left ideal of `V(λ)` if it sends each torus
relation, raising generator, and defining lowering power into that ideal. -/
theorem span_integrableRelations_le_comap_of_generators
    (hk : ∀ y, σ (k D q y - algebraMap K U (q ^ D.pairing lam y)) ∈
      Submodule.span U (integrableRelations D q lam))
    (he : ∀ i, σ (e D q i) ∈ Submodule.span U (integrableRelations D q lam))
    (hf : ∀ i, σ (f D q i ^ ((D.coweight lam i).toNat + 1)) ∈
      Submodule.span U (integrableRelations D q lam)) :
    Submodule.span U (integrableRelations D q lam) ≤
      (Submodule.span U (integrableRelations D q lam)).comap σ.toSemilinearMap := by
  refine Submodule.span_le.2 fun x hx => ?_
  rw [SetLike.mem_coe, Submodule.mem_comap, RingHom.toSemilinearMap_apply]
  rcases mem_integrableRelations_iff.1 hx with ⟨y, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact hk y
  · exact he i
  · exact hf i

/-- Let `σ` be a ring endomorphism of `U` which is semilinear along an endomorphism `τ` of `K` with
`τ q = q⁻¹`, and which inverts the `K_y`. If `σ` maps `Eᵢ` and the defining powers of `Fᵢ` into
the left ideals they generate, it preserves the left ideal which defines `V(λ)`. -/
theorem span_integrableRelations_le_comap {τ : K →+* K} (hτ : τ q = q⁻¹)
    (hc : ∀ c, σ (algebraMap K U c) = algebraMap K U (τ c)) (hk : ∀ y, σ (k D q y) = k D q (-y))
    (he : ∀ i, σ (e D q i) ∈ Submodule.span U {e D q i})
    (hf : ∀ i, σ (f D q i ^ ((D.coweight lam i).toNat + 1)) ∈
      Submodule.span U {f D q i ^ ((D.coweight lam i).toNat + 1)}) :
    Submodule.span U (integrableRelations D q lam) ≤
      (Submodule.span U (integrableRelations D q lam)).comap σ.toSemilinearMap := by
  refine span_integrableRelations_le_comap_of_generators (fun y => ?_)
    (fun i => Submodule.span_mono (Set.singleton_subset_iff.mpr
      (e_mem_integrableRelations D q lam i)) (he i))
    (fun i => Submodule.span_mono (Set.singleton_subset_iff.mpr
      (f_pow_toNat_succ_mem_integrableRelations D q lam i)) (hf i))
  simpa [hk, hc, hτ] using
    Submodule.subset_span (R := U) (k_sub_mem_integrableRelations D q lam (-y))

/-- An algebra endomorphism fixing the torus and preserving the left ideals of the raising
generators and defining lowering powers preserves the defining left ideal of `V(λ)`. -/
theorem _root_.AlgHom.span_integrableRelations_le_comap_of_fix_torus (g : U →ₐ[K] U)
    (hk : ∀ y, g (k D q y) = k D q y)
    (he : ∀ i, g (e D q i) ∈ Submodule.span U {e D q i})
    (hf : ∀ i, g (f D q i ^ ((D.coweight lam i).toNat + 1)) ∈
      Submodule.span U {f D q i ^ ((D.coweight lam i).toNat + 1)}) :
    Submodule.span U (integrableRelations D q lam) ≤
      (Submodule.span U (integrableRelations D q lam)).comap g.toRingHom.toSemilinearMap := by
  refine span_integrableRelations_le_comap_of_generators (fun y => ?_)
    (fun i => Submodule.span_mono (Set.singleton_subset_iff.mpr
      (e_mem_integrableRelations D q lam i)) (he i))
    (fun i => Submodule.span_mono (Set.singleton_subset_iff.mpr
      (f_pow_toNat_succ_mem_integrableRelations D q lam i)) (hf i))
  simpa [hk] using Submodule.subset_span (R := U) (k_sub_mem_integrableRelations D q lam y)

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
