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
left ideals they generate. This file proves that `x u_λ ↦ σ(x) u_λ` is a well-defined map of `V(λ)`,
and that it preserves every weight space. Lusztig's and Kashiwara's bar maps of `U` have these
properties.

## Main definitions and results

* `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.semilinearMap`: the map
  `x u_λ ↦ σ(x) u_λ`, for a ring endomorphism `σ` preserving the left ideal which defines `V(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.map_mem_span_integrableRelations`: a criterion for `σ` to
  preserve this ideal.
* `TauCeti.QuantizedEnvelopingAlgebra.map_mem_weightSpace_of_semilinear`: such maps preserve the
  weight spaces.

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

/-- A ring endomorphism of `U` which inverts the `K_y` and `q`, and maps `Eᵢ` and the powers of `Fᵢ`
into the left ideals they generate, preserves the left ideal which defines `V(λ)`. -/
theorem map_mem_span_integrableRelations {τ : K →+* K} (hτ : τ q = q⁻¹)
    (hc : ∀ c, σ (algebraMap K U c) = algebraMap K U (τ c)) (hk : ∀ y, σ (k D q y) = k D q (-y))
    (he : ∀ i, σ (e D q i) ∈ Submodule.span U {e D q i})
    (hf : ∀ i n, σ (f D q i ^ n) ∈ Submodule.span U {f D q i ^ n}) {x : U}
    (hx : x ∈ Submodule.span U (integrableRelations D q lam)) :
    σ x ∈ Submodule.span U (integrableRelations D q lam) := by
  have hle {r : U} (hr : r ∈ integrableRelations D q lam) :
      Submodule.span U {r} ≤ Submodule.span U (integrableRelations D q lam) :=
    Submodule.span_mono (Set.singleton_subset_iff.2 hr)
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero σ]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add σ]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    rcases mem_integrableRelations_iff.1 hx with ⟨y, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have h := k_sub_mem_integrableRelations D q lam (-y)
      rw [map_neg, zpow_neg] at h
      rw [map_sub, hk, hc, map_zpow₀, hτ, inv_zpow]
      exact Submodule.subset_span h
    · exact hle hx (he i)
    · exact hle hx (hf i _)

namespace IrreducibleIntegrable

/-- The map `x u_λ ↦ σ(x) u_λ` of `V(λ)`, for a ring endomorphism `σ` of `U` which preserves the
left ideal defining `V(λ)`. It is semilinear along `σ`. -/
def semilinearMap (h : ∀ x ∈ Submodule.span U (integrableRelations D q lam),
    σ x ∈ Submodule.span U (integrableRelations D q lam)) :
    IrreducibleIntegrable D q lam →ₛₗ[σ] IrreducibleIntegrable D q lam :=
  Submodule.mapQ _ _ σ.toSemilinearMap fun x hx => by
    rw [Submodule.mem_comap, RingHom.toSemilinearMap_apply]
    exact h x hx

variable (h : ∀ x ∈ Submodule.span (QuantizedEnvelopingAlgebra D q) (integrableRelations D q lam),
  σ x ∈ Submodule.span (QuantizedEnvelopingAlgebra D q) (integrableRelations D q lam))

@[simp]
theorem semilinearMap_highestVector :
    semilinearMap h (highestVector D q lam) = highestVector D q lam := by
  rw [highestVector_def]
  exact (Submodule.mapQ_apply _ _ _ _).trans (congrArg _ (map_one σ))

theorem semilinearMap_smul_highestVector (x : U) :
    semilinearMap h (x • highestVector D q lam) = σ x • highestVector D q lam := by
  rw [LinearMap.map_smulₛₗ, semilinearMap_highestVector]

/-- Two maps of `V(λ)` which are semilinear along the same endomorphism of `U` are equal if they
agree on `u_λ`. -/
theorem semilinear_ext {g g' : IrreducibleIntegrable D q lam →ₛₗ[σ] IrreducibleIntegrable D q lam}
    (h : g (highestVector D q lam) = g' (highestVector D q lam)) : g = g' := by
  refine LinearMap.ext (f := g) (g := g') fun w => ?_
  obtain ⟨x, rfl⟩ := exists_smul_highestVector_eq w
  rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, h]

/-- If `σ` is an involution, so is the map of `V(λ)`. -/
theorem semilinearMap_semilinearMap (hσ : Function.Involutive σ)
    (w : IrreducibleIntegrable D q lam) : semilinearMap h (semilinearMap h w) = w := by
  obtain ⟨x, rfl⟩ := exists_smul_highestVector_eq w
  rw [semilinearMap_smul_highestVector, semilinearMap_smul_highestVector, hσ]

end IrreducibleIntegrable

section Weight

variable {M N : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] [AddCommGroup N] [Module K N]
  [Module (QuantizedEnvelopingAlgebra D q) N] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]

/-- A map of `U`-modules which is semilinear along an endomorphism of `U` inverting the `K_y` and
`q` preserves the weights. -/
theorem map_mem_weightSpace_of_semilinear {τ : K →+* K} (hτ : τ q = q⁻¹)
    (hc : ∀ c, σ (algebraMap K U c) = algebraMap K U (τ c)) (hk : ∀ y, σ (k D q y) = k D q (-y))
    (g : M →ₛₗ[σ] N) {mu : X} {m : M} (hm : m ∈ weightSpace D q M mu) :
    g m ∈ weightSpace D q N mu := by
  refine mem_weightSpace.2 fun y => ?_
  have h := congrArg g (mem_weightSpace.1 hm (-y))
  rwa [LinearMap.map_smulₛₗ, hk, neg_neg, ← algebraMap_smul U (q ^ D.pairing mu (-y)),
    LinearMap.map_smulₛₗ, hc, algebraMap_smul, map_neg, map_zpow₀, hτ, inv_zpow, zpow_neg,
    inv_inv] at h

end Weight

end TauCeti.QuantizedEnvelopingAlgebra
