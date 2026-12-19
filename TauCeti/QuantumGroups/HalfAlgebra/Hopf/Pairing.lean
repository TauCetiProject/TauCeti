/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.TensorProduct.BilinMap
public import TauCeti.QuantumGroups.HalfAlgebra.Hopf
public import TauCeti.QuantumGroups.HalfAlgebra.Normalization

/-!
# Lusztig's form is a Hopf pairing for the braided coproduct

For any choice of simple-generator norms `cᵢ`, the form `B` on Lusztig's half `f` with
`B(θᵢ, θⱼ) = δᵢⱼ cᵢ` is adjoint to the braided coproduct `r`:
`B(x x′, z) = Σ B(x, z₁) B(x′, z₂)` where `r(z) = Σ z₁ ⊗ z₂`. The form exists unconditionally;
the coproduct `r`, and so the adjunction, is stated when `f` is a projective module over the
coefficient ring, which holds over a field. This is the half-algebra form of
Lusztig's characterization of the form in §1.2.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti

open BraidedTensorProduct FreeAlgebra

section Free

variable {R I G : Type*} [CommSemiring R] [DecidableEq I] [AddCommMonoid G] [DecidableEq G]
variable (𝒯 : G → Submodule R (FreeAlgebra R I)) [GradedAlgebra 𝒯]
variable {deg : I → G} (hι : ∀ i, ι R i ∈ 𝒯 (deg i))
variable (ψ : AddChar G (AddChar G R)) (c : I → R)

/-- On the free algebra, graded so that each generator `θᵢ` is homogeneous of degree `deg i`, the
form with generator norms `c` is adjoint to the free braided coproduct:
`B(x y, z) = (B ⊗ B)(x ⊗ y, Δ(z))`. -/
theorem freePairingWithNorms_mul_left_eq_tmul_freeBraidedComul
    (hψ : ∀ i j, ψ (deg i) (deg j) = ψ (deg j) (deg i)) (x y z : FreeAlgebra R I) :
    freePairingWithNorms (fun i j => ψ (deg i) (deg j)) c (x * y) z =
      LinearMap.BilinForm.tmul (freePairingWithNorms (fun i j => ψ (deg i) (deg j)) c)
        (freePairingWithNorms (fun i j => ψ (deg i) (deg j)) c)
        (x ⊗ₜ[R] y) (freeBraidedComul 𝒯 hι ψ z).toTensorProduct := by
  rw [LinearMap.BilinForm.tmul_eq_compr₂_mul']
  exact mul_left_eq_tmul_freeBraidedComul_of_freeRemove 𝒯 hι ψ hψ c
    (freePairingWithNorms_one_left _ c) (freePairingWithNorms_ι_mul_left _ c) x y z

end Free

variable {R I : Type*} [CommRing R] [DecidableEq I]
variable (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i) (c : I → R)

local notation "B" => halfPairingWithNorms χ hχ c

variable (ψ : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R))
variable (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = χ i j)
variable [Module.Projective R (Half χ hχ)]

local notation "𝒯" =>
  GradedAlgebra.wordSpan R (ι R : I → FreeAlgebra R I) (fun i => Finsupp.single i 1)
local notation "hgen" =>
  GradedAlgebra.mem_wordSpan_self (R := R) (ι R) (fun i : I => Finsupp.single i (1 : ℕ))

/-- **The form is a Hopf pairing.** Multiplication in the first argument is adjoint to the
braided coproduct: `B(x y, z) = (B ⊗ B)(x ⊗ y, r(z))`. -/
theorem halfPairingWithNorms_mul_left (x y z : Half χ hχ) :
    B (x * y) z = LinearMap.BilinForm.tmul B B (x ⊗ₜ[R] y)
      (halfComul χ hχ ψ hψ z).toTensorProduct := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  obtain ⟨y, rfl⟩ := halfMk_surjective χ hχ y
  obtain ⟨z, rfl⟩ := halfMk_surjective χ hχ z
  have hmk : (GradedAlgHom.toAlgHom (halfMkGraded χ hχ)).toLinearMap =
      (halfMk χ hχ).toLinearMap := LinearMap.ext fun y => by simp
  have he : LinearMap.BilinForm.tmul B B (halfMk χ hχ x ⊗ₜ[R] halfMk χ hχ y) ∘ₗ
      TensorProduct.map (halfMk χ hχ).toLinearMap (halfMk χ hχ).toLinearMap =
      LinearMap.BilinForm.tmul (freePairingWithNorms χ c) (freePairingWithNorms χ c)
        (x ⊗ₜ[R] y) := by
    apply TensorProduct.ext'
    intro u v
    simp
  rw [← map_mul, halfPairingWithNorms_halfMk, halfComul_halfMk, toTensorProduct_mapGraded, hmk,
    ← LinearMap.comp_apply, he]
  obtain rfl : χ = fun i j => ψ (Finsupp.single i 1) (Finsupp.single j 1) :=
    funext₂ fun i j => (hψ i j).symm
  exact freePairingWithNorms_mul_left_eq_tmul_freeBraidedComul 𝒯 hgen ψ c hχ x y z

end TauCeti
