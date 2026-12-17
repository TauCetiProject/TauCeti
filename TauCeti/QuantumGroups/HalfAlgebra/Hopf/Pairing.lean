/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.QuantumGroups.HalfAlgebra.Hopf
public import TauCeti.QuantumGroups.HalfAlgebra.Normalization

/-!
# Lusztig's form is a Hopf pairing for the braided coproduct

For any choice of simple-generator norms `cᵢ`, the form `B` on Lusztig's half `f` with
`B(θᵢ, θⱼ) = δᵢⱼ cᵢ` is adjoint to the braided coproduct `r`:
`B(x x′, z) = Σ B(x, z₁) B(x′, z₂)` where `r(z) = Σ z₁ ⊗ z₂`. It pairs distinct multidegrees to
zero. This is the half-algebra form of Lusztig's characterization of the form in §1.2.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti

open BraidedTensorProduct FreeAlgebra

variable {R I : Type*} [CommRing R] [DecidableEq I]
variable (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i) (c : I → R)

local notation "B" => halfPairingWithNorms χ hχ c

/-- The form with generator norms pairs distinct multidegree components to zero. -/
theorem halfPairingWithNorms_eq_zero_of_mem_halfGradedPiece_of_ne {μ ν : I →₀ ℕ} (h : μ ≠ ν)
    {x y : Half χ hχ} (hx : x ∈ halfGradedPiece χ hχ μ) (hy : y ∈ halfGradedPiece χ hχ ν) :
    B x y = 0 := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGradedPiece_iff χ hχ).mp hx
  rw [halfPairingWithNorms_apply, halfScale_halfMk]
  refine halfPairing_eq_zero_of_mem_halfGradedPiece_of_ne χ hχ h ?_ hy
  refine (mem_halfGradedPiece_iff χ hχ).mpr ⟨_, ?_, rfl⟩
  rw [GradedAlgebra.wordSpan_single_eq_span_range] at ha ⊢
  refine Submodule.mem_comap.mp
    ((Submodule.span_le (p := Submodule.comap (diagScale c).toLinearMap _)).mpr ?_ ha)
  rintro _ ⟨w, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, diagScale_list_prod]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)

variable (ψ : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R))
variable (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = χ i j)
variable [Module.Projective R (Half χ hχ)]

local notation "𝒯" =>
  GradedAlgebra.wordSpan R (ι R : I → FreeAlgebra R I) (fun i => Finsupp.single i 1)
local notation "hgen" =>
  GradedAlgebra.mem_wordSpan_self (R := R) (ι R) (fun i : I => Finsupp.single i (1 : ℕ))

omit [Module.Projective R (Half χ hχ)] in
include hχ hψ in
private theorem freePairingWithNorms_mul_left (x y z : FreeAlgebra R I) :
    freePairingWithNorms χ c (x * y) z =
      LinearMap.BilinForm.tmul (freePairingWithNorms χ c) (freePairingWithNorms χ c)
        (x ⊗ₜ[R] y) (freeBraidedComul 𝒯 hgen ψ z).toTensorProduct := by
  obtain rfl : χ = fun i j => ψ (Finsupp.single i 1) (Finsupp.single j 1) :=
    funext₂ fun i j => (hψ i j).symm
  set D := freePairingWithNorms (fun i j => ψ (Finsupp.single i 1) (Finsupp.single j 1)) c
  have hDD : LinearMap.BilinForm.tmul D D =
      (LinearMap.BilinMap.tmul D D).compr₂ (LinearMap.mul' R R) := by
    apply TensorProduct.ext'
    intro a b
    apply TensorProduct.ext'
    intro a' b'
    simp [mul_comm]
  rw [hDD]
  exact mul_left_eq_tmul_freeBraidedComul_of_freeRemove 𝒯 hgen ψ hχ c
    (freePairingWithNorms_one_left _ c) (freePairingWithNorms_ι_mul_left _ c) x y z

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
  exact freePairingWithNorms_mul_left χ hχ c ψ hψ x y z

end TauCeti
