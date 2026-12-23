/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Cocharacter
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Jumps

/-!
# The torus of a seed Hodge–Tate frame

Adapted from `New.GaloisRep.card_eq_and_eventually_charpoly_eq_of_hasNoSmallRelations` in
`src/Lib/GaloisRep/Main/SeedRepresentation.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix Function Filter Topology PadicComplex

namespace TauCeti.GaloisRep

variable {ℓ : ℕ} [Fact ℓ.Prime] {E Ω : Type*} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  [Normal E Ω] [IsAlgClosed Ω] {b : ℕ} {A : ValuationSubring Ω}

/-- The row equation of a Hodge–Tate frame puts its weight torus in every polynomial zero locus
that contains the shifted representation near the identity. -/
theorem aeval_seedTorus_eq_zero_of_row_frame (L : PadicPlaceEmbedding ℓ A)
    (r : (Ω ≃ₐ[E] Ω) →* GL (Fin b) (PadicAlgCl ℓ)) (Q : GL (Fin b) ℂ_[ℓ]) (κ : Fin b → ℤ)
    (hrow : ∀ᶠ g : A.decompositionSubgroup E in comap (L.toGal E) (𝓝 1),
      ∀ i j, ((Q : Matrix (Fin b) (Fin b) ℂ_[ℓ]) *
        (r g.val : Matrix (Fin b) (Fin b) (PadicAlgCl ℓ)).map (algebraMap _ ℂ_[ℓ])) i j =
        twist (-κ i) (L.toGal E g).toRingEquiv * L.toGal E g • (Q : Matrix _ _ ℂ_[ℓ]) i j)
    (F : MvPolynomial (Fin b × Fin b) ℂ_[ℓ])
    (hF : ∀ᶠ g in 𝓝 1, MvPolynomial.aeval (uncurry ((Q : Matrix (Fin b) (Fin b) ℂ_[ℓ]) *
      (r g : Matrix (Fin b) (Fin b) (PadicAlgCl ℓ)).map (algebraMap _ ℂ_[ℓ]))) F = 0) :
    MvPolynomial.aeval (uncurry
      (diagonal (fun j ↦ AddMonoidAlgebra.single (κ j) (1 : ℂ_[ℓ])) *
        (Q : Matrix (Fin b) (Fin b) ℂ_[ℓ]).map
          (algebraMap ℂ_[ℓ] (AddMonoidAlgebra ℂ_[ℓ] ℤ)))) F = 0 := by
  let G := PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ
  have htop := L.isOpenEmbedding_toGal E
  have hj : Set.range (L.toGal E) ∈ 𝓝 (1 : G) :=
    htop.isOpen_range.mem_nhds ⟨1, map_one _⟩
  have hcomap : comap (L.toGal E) (𝓝 (1 : G)) = 𝓝 1 := by
    simpa only [map_one] using
      (htop.isEmbedding.nhds_eq_comap (1 : A.decompositionSubgroup E)).symm
  have hF' := continuousAt_subtypeVal (x := (1 : A.decompositionSubgroup E)) hF
  rw [← hcomap] at hF'
  have hnear : ∀ᶠ g : G in 𝓝 1, MvPolynomial.eval
      (fun i : Fin b × Fin b ↦ twist (-κ i.1) g.toRingEquiv * g • (Q : Matrix _ _ ℂ_[ℓ]) i.1 i.2)
      F = 0 := by
    rw [← Filter.map_comap_of_mem hj, Filter.eventually_map]
    filter_upwards [hF', hrow] with g hg hrowg
    rw [← MvPolynomial.aeval_eq_eval]
    change MvPolynomial.aeval (uncurry ((Q : Matrix (Fin b) (Fin b) ℂ_[ℓ]) *
      (r g.val : Matrix (Fin b) (Fin b) (PadicAlgCl ℓ)).map (algebraMap _ ℂ_[ℓ]))) F = 0 at hg
    have h_eq : (fun i : Fin b × Fin b ↦ twist (-κ i.1) (L.toGal E g).toRingEquiv *
        L.toGal E g • (Q : Matrix _ _ ℂ_[ℓ]) i.1 i.2) =
        uncurry ((Q : Matrix (Fin b) (Fin b) ℂ_[ℓ]) *
          (r g.val : Matrix (Fin b) (Fin b) (PadicAlgCl ℓ)).map (algebraMap _ ℂ_[ℓ])) :=
      funext fun i ↦ (hrowg i.1 i.2).symm
    rwa [h_eq]
  convert aeval_C_mul_T_eq_zero_of_eventually_eval_twist_eq_zero hnear using 2
  congr 1
  funext i
  simp only [uncurry, diagonal_mul, Matrix.map_apply, ← LaurentPolynomial.C_eq_algebraMap]
  rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C,
    AddMonoidAlgebra.single_mul_single, add_zero, one_mul]

end TauCeti.GaloisRep

#lint only simpNF unusedArguments
