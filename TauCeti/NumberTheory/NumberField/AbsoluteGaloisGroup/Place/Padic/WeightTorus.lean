/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Cocharacter
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Jumps

/-!
# Polynomial vanishing on the translate of a weight torus

A twisted row equation for the matrices `Q * r g` transfers polynomial vanishing near
the identity to the translate of the weight torus by `Q`. This supplies the weight-torus
hypothesis in the rank criterion for continuous representations.

Adapted from `New.GaloisRep.card_eq_and_eventually_charpoly_eq_of_hasNoSmallRelations` in
`src/Lib/GaloisRep/Main/SeedRepresentation.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix Function Filter Topology PadicComplex

namespace TauCeti.GaloisRep

variable {ℓ : ℕ} [Fact ℓ.Prime] {E Ω : Type*} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  [Normal E Ω] [IsAlgClosed Ω] {N : Type*} [Fintype N] [DecidableEq N] {A : ValuationSubring Ω}

/-- Suppose each entry at `(i, j)` of `Q * (r g).map (algebraMap _ ℂ_[ℓ])` equals
`twist (-κ i) g * g • Q i j` along the decomposition subgroup near the identity, with the action
and twist taken via `L.toGal E`. A polynomial vanishing at these matrices near the identity
vanishes at `diagonal (fun i ↦ T ^ κ i) * Q` over the Laurent polynomial ring. -/
theorem aeval_diagonal_single_mul_map_eq_zero_of_eventually_eq_twist_mul_smul
    (L : PadicPlaceEmbedding ℓ A) (r : (Ω ≃ₐ[E] Ω) → Matrix N N (PadicAlgCl ℓ))
    (Q : Matrix N N ℂ_[ℓ]) (κ : N → ℤ)
    (hrow : ∀ᶠ g : A.decompositionSubgroup E in comap (L.toGal E) (𝓝 1),
      ∀ i j, (Q *
        (r g.val).map (algebraMap _ ℂ_[ℓ])) i j =
        twist (-κ i) (L.toGal E g).toRingEquiv * L.toGal E g • Q i j)
    (F : MvPolynomial (N × N) ℂ_[ℓ])
    (hF : ∀ᶠ g in 𝓝 1, MvPolynomial.aeval (uncurry (Q *
      (r g).map (algebraMap _ ℂ_[ℓ]))) F = 0) :
    MvPolynomial.aeval (uncurry
      (diagonal (fun j ↦ AddMonoidAlgebra.single (κ j) (1 : ℂ_[ℓ])) *
        Q.map
          (algebraMap ℂ_[ℓ] (AddMonoidAlgebra ℂ_[ℓ] ℤ)))) F = 0 := by
  let G := PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ
  have htop := L.isOpenEmbedding_toGal E
  have hj : Set.range (L.toGal E) ∈ 𝓝 (1 : G) :=
    htop.isOpen_range.mem_nhds ⟨1, map_one _⟩
  have hcomap : comap (L.toGal E) (𝓝 (1 : G)) = 𝓝 1 := by
    simpa only [map_one] using
      (htop.isEmbedding.nhds_eq_comap (1 : A.decompositionSubgroup E)).symm
  have hF' : ∀ᶠ g : A.decompositionSubgroup E in 𝓝 1,
      MvPolynomial.aeval (uncurry (Q * (r g.val).map (algebraMap _ ℂ_[ℓ]))) F = 0 :=
    continuousAt_subtypeVal (x := (1 : A.decompositionSubgroup E)) hF
  rw [← hcomap] at hF'
  have hnear : ∀ᶠ g : G in 𝓝 1, MvPolynomial.eval
      (fun i : N × N ↦ twist (-κ i.1) g.toRingEquiv * g • Q i.1 i.2)
      F = 0 := by
    rw [← Filter.map_comap_of_mem hj, Filter.eventually_map]
    filter_upwards [hF', hrow] with g hg hrowg
    rw [← MvPolynomial.aeval_eq_eval]
    have h_eq : (fun i : N × N ↦ twist (-κ i.1) (L.toGal E g).toRingEquiv *
        L.toGal E g • Q i.1 i.2) =
        uncurry (Q *
          (r g.val).map (algebraMap _ ℂ_[ℓ])) :=
      funext fun i ↦ (hrowg i.1 i.2).symm
    rwa [h_eq]
  convert aeval_C_mul_T_eq_zero_of_eventually_eval_twist_eq_zero hnear using 2
  congr 1
  funext i
  simp only [uncurry, diagonal_mul, Matrix.map_apply, ← LaurentPolynomial.C_eq_algebraMap]
  rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C,
    AddMonoidAlgebra.single_mul_single, add_zero, one_mul]

end TauCeti.GaloisRep
