/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.TensorDecomposition
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Labeling

/-!
# The filtration of a tensor product of binary forms

Let `R` be a commutative Noetherian ring and let `R_d` be the representation of `SL₂` on the binary
forms of degree `d` over `R`. The representation `R_a ⊗ R_b` has a filtration with `min a b + 1`
steps and the successive quotients `R_|a-b|, R_(|a-b|+2), …, R_(a+b)`, in this order from the bottom
(`TauCeti.SpecialLinear.exists_finiteFlag_tensor_binaryForms`). It is obtained by iterating the
sequence `0 → R_a ⊗ R_b → R_(a+1) ⊗ R_(b+1) → R_(a+b+2) → 0`.

Over a field of characteristic zero the filtration splits, which is the Clebsch–Gordan rule
`TauCeti.SpecialLinear.nonempty_tensor_binaryForms_iso_biproduct`. In characteristic `p` it need not
split.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), II.4.21.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.SpecialLinear

universe u

variable (R : Type u) [CommRing R] [IsNoetherianRing R]

attribute [local instance] polynomialComodule Comodule.tensor

/-- **The filtration of a tensor product of binary forms** over a commutative Noetherian ring:
`R_a ⊗ R_b` has a finite flag whose successive quotients are, from the bottom, the binary forms of
degrees `|a - b|, |a - b| + 2, …, a + b`. The smallest degree is written `a + b - 2 * min a b`. -/
theorem exists_finiteFlag_tensor_binaryForms (a b : ℕ) :
    ∃ F : (ExactStructure.abelian
        (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))).FiniteFlag
        (ObjectProperty.ofObj fun d : ℕ ↦ FGComoduleCat.of (binaryForms R d)).isoClosure
        (FGComoduleCat.of (binaryForms R a) ⊗ FGComoduleCat.of (binaryForms R b))
        (min a b + 1),
      F.IsLabeling (fun d : ℕ ↦ FGComoduleCat.of (binaryForms R d))
        fun c ↦ a + b - 2 * min a b + 2 * c := by
  let Θ (d : ℕ) : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2) :=
    FGComoduleCat.of (binaryForms R d)
  have hΘ (d : ℕ) : (ObjectProperty.ofObj Θ).isoClosure (Θ d) :=
    (ObjectProperty.ofObj Θ).le_isoClosure _ ⟨d⟩
  -- When the smaller degree is zero, multiplication is an isomorphism.
  have hzero {a b : ℕ} (h : a = 0 ∨ b = 0) :
      ∃ F : (ExactStructure.abelian _).FiniteFlag (ObjectProperty.ofObj Θ).isoClosure
        (Θ a ⊗ Θ b) (min a b + 1), F.IsLabeling Θ fun c ↦ a + b - 2 * min a b + 2 * c := by
    have hmin : min a b = 0 := by omega
    let e : Θ a ⊗ Θ b ≅ Θ (a + b) := FGComoduleCat.isoOfLinearEquiv
      (LinearEquiv.ofBijective (binaryFormsMulHom R a b).toLinearMap
        (binaryFormsMulHom_bijective h))
      (binaryFormsMulHom R a b).map_coact
    rw [hmin]
    refine ⟨(ExactStructure.FiniteFlag.single _ (hΘ (a + b))).ofIso e.symm, ?_⟩
    rw [ExactStructure.FiniteFlag.isLabeling_ofIso, ExactStructure.FiniteFlag.isLabeling_single]
    exact ⟨Iso.refl _⟩
  induction a generalizing b with
  | zero => exact hzero (.inl rfl)
  | succ a ih =>
    cases b with
    | zero => exact hzero (.inr rfl)
    | succ b =>
      obtain ⟨F, hF⟩ := ih b
      have hS := (ExactStructure.abelian_conflation _).2 (binaryFormsShortComplex_shortExact R a b)
      have hl : (fun c : Fin (min a b + 1 + 1) ↦
          a + 1 + (b + 1) - 2 * (min a b + 1) + 2 * (c : ℕ)) =
          Fin.snoc (fun c : Fin (min a b + 1) ↦ a + b - 2 * min a b + 2 * (c : ℕ))
            (a + 1 + (b + 1)) := by
        funext c
        refine Fin.lastCases ?_ (fun c ↦ ?_) c
        · simp only [Fin.snoc_last, Fin.val_last]
          omega
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          omega
      rw [Nat.succ_min_succ, hl]
      exact ⟨F.snoc hS (hΘ _), (ExactStructure.FiniteFlag.isLabeling_snoc ..).2 ⟨hF, ⟨Iso.refl _⟩⟩⟩

end TauCeti.SpecialLinear
