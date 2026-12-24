/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Chevalley.RankOne
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Datum
import TauCeti.Data.Fin.DistinctPairs.Two

/-!
# Full-toral Kostant normal forms for the diagonal root datum of GL₂

These examples use a supplied Chevalley constant table on the native GL₂ diagonal root
indices. The two standard diagonal cocharacters remain separate: the opposite-root
commutator is their difference, rather than a new toral basis element. In particular
this application uses a rank-two toral lattice for a rank-one root system. The enumeration of the
two roots and the basis of the cocharacters are public, for use in other examples.
-/

public section

open Module RootPairing.ChevalleyLieAlgebra TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace TauCeti.Examples

universe u

/-- The two roots of `GL₂`, by their source: first `e₀ - e₁`, then `e₁ - e₀`. -/
def glTwoRoots : Fin 2 ≃ GeneralLinear.DiagonalRootIndex.{u} 2 :=
  finTwoDistinctPairsEquiv.trans
    (Equiv.subtypeEquiv (Equiv.ulift.symm.prodCongr Equiv.ulift.symm) fun p ↦ by simp)

/-- The root with the source `a` is `e_a - e_{a + 1}`. -/
@[simp]
theorem glTwoRoots_apply_coe (a : Fin 2) :
    (glTwoRoots a : ULift.{u} (Fin 2) × ULift.{u} (Fin 2)) = (ULift.up a, ULift.up (a + 1)) := by
  simp [glTwoRoots]

/-- The two coordinate cocharacters of the diagonal torus of `GL₂`. -/
noncomputable def glTwoCocharacters : Basis (Fin 2) ℤ (ULift.{u} (Fin 2) → ℤ) :=
  (Pi.basisFun ℤ (ULift (Fin 2))).reindex Equiv.ulift

/-- The cocharacter `a` is the coordinate vector at `a`. -/
@[simp]
theorem glTwoCocharacters_apply (a : Fin 2) :
    glTwoCocharacters a = Pi.single (ULift.up a) 1 := by
  simp [glTwoCocharacters]

/-- The GL₂ integral basis has two toral exponents and two root exponents. -/
theorem nonempty_basis_kostantForm_glTwo
    (c : (GeneralLinear.diagonalRootDatum.{u} 2).ChevalleyConstants) :
    Nonempty (Basis ((ℕ × (Fin 2 → ℕ)) × ℕ) ℤ
      (kostantForm (fun i => (1 : ℚ) ⊗ₜ[ℤ] root c i)
        (fun j => (1 : ℚ) ⊗ₜ[ℤ] cartan c (glTwoCocharacters j)))) :=
  ⟨rankOneKostantBasis c glTwoCocharacters glTwoRoots⟩

attribute [local instance 100] LieRing.ofAssociativeRing

-- EF = FE + H_(1,0) - H_(0,1) in the standard basis of the whole cocharacter lattice.
example (c : (GeneralLinear.diagonalRootDatum.{u} 2).ChevalleyConstants) :
    _root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] root c (glTwoRoots 0)) *
        _root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] root c (glTwoRoots 1)) =
      _root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] root c (glTwoRoots 1)) *
        _root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] root c (glTwoRoots 0)) +
      _root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] cartan c (glTwoCocharacters 0)) -
      _root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] cartan c (glTwoCocharacters 1)) := by
  have hcoroot : (GeneralLinear.diagonalRootDatum.{u} 2).coroot (glTwoRoots 0) =
      glTwoCocharacters 0 - glTwoCocharacters 1 := by
    ext a
    rcases a with ⟨a⟩
    fin_cases a <;> simp [glTwoRoots, glTwoCocharacters, Pi.basisFun_apply]
  have h := (_root_.UniversalEnvelopingAlgebra.ι ℚ).map_lie
    ((1 : ℚ) ⊗ₜ[ℤ] root c (glTwoRoots 0)) ((1 : ℚ) ⊗ₜ[ℤ] root c (glTwoRoots 1))
  have hbracket := tmul_root_lie_tmul_root_reflectionPerm c (glTwoRoots 0)
  have hperm := (GeneralLinear.diagonalRootDatum.{u} 2).eq_reflectionPerm_self_of_equiv_fin_two
    ((Equiv.swap 0 1).trans glTwoRoots)
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hperm
  rw [← hperm, hcoroot] at hbracket
  simp only [hbracket, map_sub, TensorProduct.tmul_sub,
    LieRing.of_associative_ring_bracket] at h
  apply (sub_eq_iff_eq_add.mp h.symm).trans
  abel

end TauCeti.Examples
