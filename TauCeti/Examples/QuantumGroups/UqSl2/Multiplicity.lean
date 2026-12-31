/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.QuantumGroups.UqSl2.Multiplicity
public import TauCeti.QuantumGroups.UqSl2.Character
public import Mathlib.LinearAlgebra.Matrix.Unique

/-!
# Finite signed ladder support at one half

The module `L₀⁻ × L₁⁺` has two distinct simple summands and two scalar commutant blocks.
Two copies of `L₀⁻` give a full two-by-two matrix algebra, and a single copy gives the
complex scalars. These examples use the actual signed support and algebra equivalences.
-/

public section

namespace TauCeti.UqSl2.Examples

/-- One half is a generic quantum parameter over the complex numbers. -/
theorem isGenericQuantumParameter_half : IsGenericQuantumParameter (1 / 2 : ℂ) := by
  apply isGenericQuantumParameter_iff.mpr
  refine ⟨by norm_num, fun n hn h => ?_⟩
  have hnorm := Complex.norm_eq_one_of_pow_eq_one h hn.ne'
  norm_num [norm_div] at hnorm

instance : Fact ((1 / 2 : ℂ) ≠ 0) := ⟨isGenericQuantumParameter_half.ne_zero⟩

/-- The product of the distinct signed simple modules `L₀⁻` and `L₁⁺`. -/
abbrev HalfTwoLadders := LadderModule (1 / 2 : ℂ) 0 (-1) × LadderModule (1 / 2 : ℂ) 1 1

/-- All Hom multiplicities of `L₀⁻ × L₁⁺`, including the absent signed labels. -/
theorem finrank_linearMap_ladderModule_halfTwoLadders (m : ℕ) (ε : ℤˣ) :
    Module.finrank ℂ (LadderModule (1 / 2 : ℂ) m ε →ₗ[UqSl2 (1 / 2 : ℂ)] HalfTwoLadders) =
      (if m = 0 ∧ ε = -1 then 1 else 0) + (if m = 1 ∧ ε = 1 then 1 else 0) := by
  exact finrank_linearMap_ladderModule_prod isGenericQuantumParameter_half m 0 1 ε (-1) 1

/-- Exactly the two displayed signed labels occur in `L₀⁻ × L₁⁺`. -/
theorem ladderSupport_halfTwoLadders :
    ladderSupport HalfTwoLadders isGenericQuantumParameter_half = {(0, -1), (1, 1)} := by
  classical
  ext p
  simp only [mem_ladderSupport, finrank_linearMap_ladderModule_halfTwoLadders, Finset.mem_insert,
    Finset.mem_singleton, Prod.ext_iff]
  by_cases h0 : p.1 = 0 ∧ p.2 = -1 <;> by_cases h1 : p.1 = 1 ∧ p.2 = 1 <;>
    simp [h0, h1]

/-- Each occurring signed label has a one-dimensional Hom multiplicity space. -/
theorem finrank_linearMap_ladderModule_halfTwoLadders_of_mem
    (p : ladderSupport HalfTwoLadders isGenericQuantumParameter_half) :
    Module.finrank ℂ (LadderModule (1 / 2 : ℂ) p.val.1 p.val.2
      →ₗ[UqSl2 (1 / 2 : ℂ)] HalfTwoLadders) = 1 := by
  have hp := p.property
  simp only [ladderSupport_halfTwoLadders, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> simp [hp, finrank_linearMap_ladderModule_halfTwoLadders]

/-- The commutant of `L₀⁻ × L₁⁺` is the product of two complex scalar algebras. -/
theorem nonempty_end_algEquiv_halfTwoLadders :
    Nonempty (Module.End (UqSl2 (1 / 2 : ℂ)) HalfTwoLadders ≃ₐ[ℂ] ℂ × ℂ) := by
  classical
  obtain ⟨e⟩ := nonempty_end_algEquiv_pi_matrix_ladderSupport
    HalfTwoLadders isGenericQuantumParameter_half
  let factors := AlgEquiv.piCongrRight fun p :
      ladderSupport HalfTwoLadders isGenericQuantumParameter_half =>
    (Matrix.reindexAlgEquiv ℂ ℂ
      (finCongr (finrank_linearMap_ladderModule_halfTwoLadders_of_mem p))).trans
      (Matrix.uniqueAlgEquiv (m := Fin 1) (R := ℂ) (A := ℂ))
  let index := (Finset.equivFinOfCardEq
    (s := ladderSupport HalfTwoLadders isGenericQuantumParameter_half) (n := 2)
    (by rw [ladderSupport_halfTwoLadders]; simp)).symm
  let toTwo := (AlgEquiv.piCongrLeft ℂ
    (fun _ : ladderSupport HalfTwoLadders isGenericQuantumParameter_half => ℂ) index).symm
  let toProd : (Fin 2 → ℂ) ≃ₐ[ℂ] ℂ × ℂ :=
    AlgEquiv.ofCommutes (e := RingEquiv.piFinTwo fun _ : Fin 2 => ℂ) (fun _ => rfl)
  exact ⟨e.trans (factors.trans (toTwo.trans toProd))⟩

/-- Two copies of the same signed simple give a genuine two-by-two matrix block. -/
abbrev HalfRepeatedLadder := LadderModule (1 / 2 : ℂ) 0 (-1) ×
  LadderModule (1 / 2 : ℂ) 0 (-1)

/-- The repeated signed ladder has exactly one multiplicity, equal to two. -/
theorem finrank_linearMap_ladderModule_halfRepeatedLadder (m : ℕ) (ε : ℤˣ) :
    Module.finrank ℂ (LadderModule (1 / 2 : ℂ) m ε
      →ₗ[UqSl2 (1 / 2 : ℂ)] HalfRepeatedLadder) = if m = 0 ∧ ε = -1 then 2 else 0 := by
  classical
  simpa only [ite_add_ite, Nat.reduceAdd] using
    finrank_linearMap_ladderModule_prod isGenericQuantumParameter_half m 0 0 ε (-1) (-1)

/-- The repeated ladder's support is the actual negative zero highest-weight label. -/
theorem ladderSupport_halfRepeatedLadder :
    ladderSupport HalfRepeatedLadder isGenericQuantumParameter_half = {(0, -1)} := by
  classical
  ext p
  simp only [mem_ladderSupport, finrank_linearMap_ladderModule_halfRepeatedLadder,
    Finset.mem_singleton,
    Prod.ext_iff]
  split_ifs <;> simp_all

/-- The repeated isotypic example has a full matrix algebra as its actual commutant. -/
theorem nonempty_end_algEquiv_halfRepeatedLadder :
    Nonempty (Module.End (UqSl2 (1 / 2 : ℂ)) HalfRepeatedLadder ≃ₐ[ℂ]
      Matrix (Fin 2) (Fin 2) ℂ) := by
  exact nonempty_end_algEquiv_matrix_of_ladderSupport_eq_singleton HalfRepeatedLadder
    isGenericQuantumParameter_half (0, -1) 2 ladderSupport_halfRepeatedLadder
    (by simp [finrank_linearMap_ladderModule_halfRepeatedLadder])

/-- A single negative ladder has just its own multiplicity-one signed label. -/
theorem finrank_linearMap_ladderModule_halfSingleLadder (m : ℕ) (ε : ℤˣ) :
    Module.finrank ℂ (LadderModule (1 / 2 : ℂ) m ε
      →ₗ[UqSl2 (1 / 2 : ℂ)] LadderModule (1 / 2 : ℂ) 0 (-1)) =
        if m = 0 ∧ ε = -1 then 1 else 0 := by
  exact finrank_linearMap_ladderModule_ladderModule isGenericQuantumParameter_half m 0 ε (-1)

/-- The one-ladder example has singleton signed support. -/
theorem ladderSupport_halfSingleLadder :
    ladderSupport (LadderModule (1 / 2 : ℂ) 0 (-1)) isGenericQuantumParameter_half = {(0, -1)} := by
  classical
  ext p
  simp only [mem_ladderSupport, finrank_linearMap_ladderModule_halfSingleLadder,
    Finset.mem_singleton, Prod.ext_iff]
  split_ifs <;> simp_all

/-- The singleton-support calculation recovers the scalar commutant of a simple ladder module. -/
example :
    Nonempty (Module.End (UqSl2 (1 / 2 : ℂ)) (LadderModule (1 / 2 : ℂ) 0 (-1)) ≃ₐ[ℂ] ℂ) := by
  obtain ⟨e⟩ := nonempty_end_algEquiv_matrix_of_ladderSupport_eq_singleton
    (LadderModule (1 / 2 : ℂ) 0 (-1)) isGenericQuantumParameter_half (0, -1) 1
    ladderSupport_halfSingleLadder (by simp [finrank_linearMap_ladderModule_halfSingleLadder])
  exact ⟨e.trans (Matrix.uniqueAlgEquiv (m := Fin 1) (R := ℂ) (A := ℂ))⟩

end TauCeti.UqSl2.Examples
