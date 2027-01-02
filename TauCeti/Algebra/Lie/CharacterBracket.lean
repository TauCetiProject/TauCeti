/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.GroupWithZero.Action.Hom
public import Mathlib.Algebra.Module.NatInt

import Mathlib.Tactic.Ring

/-!
# Bracket characters of logarithmic fields

The character of a bracket is obtained by evaluating each input character on the other
field's tangent direction. This is the logarithmic bracket in Mandel,
*Scattering diagrams, theta functions, and refined tropical curve counts*, Example 2.1(i).
For integral characters it gives the contracted normal of a bracket of directed walls.

Adapted from `Mei/Geometry/ScatteringDiagram/WallSpace/Basic.lean` at commit
`7f1e4c7714fb020473694755ad8748c8f15d0e7f` (Apache 2.0).
-/

public section

namespace TauCeti

variable {Γ Λ : Type*} [AddCommMonoid Γ] [AddCommMonoid Λ]

/-- The bracket character contracts each character against the other degree's tangent vector. -/
def bracketCharacter {R : Type*} [CommRing R] (ρ : Γ →+ Λ) (n n' : Γ)
    (m m' : Λ →+ R) : Λ →+ R :=
  m (ρ n') • m' - m' (ρ n) • m

/-- The bracket character is the difference of the two scaled input characters. -/
theorem bracketCharacter_def {R : Type*} [CommRing R] (ρ : Γ →+ Λ) (n n' : Γ)
    (m m' : Λ →+ R) :
    bracketCharacter ρ n n' m m' = m (ρ n') • m' - m' (ρ n) • m := (rfl)

/-- Evaluate the bracket character on a tangent vector. -/
@[simp]
theorem bracketCharacter_apply {R : Type*} [CommRing R] (ρ : Γ →+ Λ) (n n' : Γ)
    (m m' : Λ →+ R) (v : Λ) :
    bracketCharacter ρ n n' m m' v = m (ρ n') * m' v - m' (ρ n) * m v := (rfl)

/-- On integer multiples of two directions, the cross contractions scale by the
opposite multipliers. -/
@[simp]
theorem bracketCharacter_zsmul {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
    (ρ : Γ →+ Λ) (n n' : Γ) (m m' : Λ →+ R) (a b : ℤ) :
    bracketCharacter ρ (a • n) (b • n') m m' =
      ((b : R) * m (ρ n')) • m' - ((a : R) * m' (ρ n)) • m := by
  have scale (χ : Λ →+ R) (k : ℤ) (d : Γ) : χ (ρ (k • d)) = (k : R) * χ (ρ d) := by
    simpa [zsmul_eq_mul] using (χ.comp ρ).map_zsmul k d
  simp [bracketCharacter_def, scale]

/-- Rescaling the two input characters by `a` and `b` rescales the bracket character by `a * b`. -/
theorem bracketCharacter_smul_smul {R : Type*} [CommRing R] (ρ : Γ →+ Λ) (n n' : Γ)
    (m m' : Λ →+ R) (a b : R) :
    bracketCharacter ρ n n' (a • m) (b • m') = (a * b) • bracketCharacter ρ n n' m m' := by
  ext v
  simp only [bracketCharacter_apply, AddMonoidHom.smul_apply, smul_eq_mul]
  ring

/-- The bracket character annihilates the common kernel of the two input characters. -/
theorem inf_ker_le_ker_bracketCharacter {R Λ : Type*} [CommRing R] [AddCommGroup Λ]
    (ρ : Γ →+ Λ) (n n' : Γ) (m m' : Λ →+ R) :
    m.ker ⊓ m'.ker ≤ (bracketCharacter ρ n n' m m').ker := by
  intro v hv
  obtain ⟨hm, hm'⟩ := AddSubgroup.mem_inf.mp hv
  simp [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker.mp hm, AddMonoidHom.mem_ker.mp hm']

/-- The bracket character with both directions equal to `n` vanishes at `ρ n`. -/
@[simp↓]
theorem bracketCharacter_apply_same {R : Type*} [CommRing R] (ρ : Γ →+ Λ) (n : Γ)
    (m m' : Λ →+ R) : bracketCharacter ρ n n m m' (ρ n) = 0 := by
  simp [mul_comm (m (ρ n)) (m' (ρ n))]

/-- The bracket of two tangent characters vanishes on the sum direction. -/
theorem bracketCharacter_apply_add_eq_zero {R : Type*} [CommRing R] (ρ : Γ →+ Λ)
    {n n' : Γ} {m m' : Λ →+ R} (hm : m (ρ n) = 0) (hm' : m' (ρ n') = 0) :
    bracketCharacter ρ n n' m m' (ρ (n + n')) = 0 := by
  simp [hm, hm', mul_comm]

/-- Character pullback commutes with the bracket when the two pairs of directions agree
under the tangent map. -/
theorem bracketCharacter_comp {R Γ' Λ' : Type*} [CommRing R]
    [AddCommMonoid Γ'] [AddCommMonoid Λ'] (ρ : Γ →+ Λ) (ρ' : Γ' →+ Λ')
    (T : Λ →+ Λ') {n n' : Γ} {p p' : Γ'}
    (h : T (ρ n) = ρ' p) (h' : T (ρ n') = ρ' p') (m m' : Λ' →+ R) :
    bracketCharacter ρ n n' (m.comp T) (m'.comp T) =
      (bracketCharacter ρ' p p' m m').comp T := by
  ext v
  simp only [bracketCharacter_apply, AddMonoidHom.comp_apply, h, h']

/-- Composing characters with a homomorphism of coefficient rings commutes with the bracket
character. -/
theorem bracketCharacter_ringHom_comp {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (ρ : Γ →+ Λ) (n n' : Γ) (m m' : Λ →+ R) :
    bracketCharacter ρ n n' (f.toAddMonoidHom.comp m) (f.toAddMonoidHom.comp m') =
      f.toAddMonoidHom.comp (bracketCharacter ρ n n' m m') := by
  ext v
  simp

end TauCeti
