/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Hom
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import TauCeti.Algebra.PositiveDegrees.Map

/-!
# Tropical vertex pairings

A tropical pairing transports degrees by a positive degree map and transports characters
linearly, preserving their evaluations on the corresponding spatial degrees. The character map
is defined on a chosen submodule of characters.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Algebra/Lie/Logarithmic/Pairing/Basic.lean` at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

noncomputable section

namespace TauCeti

variable {R Γ Λ Γ' Λ' : Type*} [CommSemiring R]
  [AddCommMonoid Γ] [AddCommMonoid Λ] [AddCommMonoid Γ'] [AddCommMonoid Λ']

variable {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}

/-- A positive degree map and a linear map on selected characters that preserves evaluations
on the spatial directions of allowed degrees. -/
@[ext]
structure TropicalPairing (d : PositiveDegrees Γ) (e : PositiveDegrees Γ')
    (ρ : Γ →+ Λ) (ρ' : Γ' →+ Λ') (U : Submodule R (Λ →+ R)) where
  /-- The degree map and its cutoff modulus. -/
  degreeMap : PositiveDegreeMap d e
  /-- The image character, defined linearly on the chosen submodule. -/
  characterMap : U →ₗ[R] (Λ' →+ R)
  /-- Evaluation on allowed degrees agrees before and after transport. -/
  eval_eq : ∀ (m : U) {n : Γ}, n ∈ d.monoid →
    characterMap m (ρ' (degreeMap n)) = m.val (ρ n)

namespace TropicalPairing

/-- A spatial isomorphism commuting with the degree map on allowed degrees gives a pairing
by precomposing characters with the inverse spatial map. -/
def ofSpatialEquiv (T : PositiveDegreeMap d e) (S : Λ ≃+ Λ')
    (h : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n)) (U : Submodule R (Λ →+ R)) :
    TropicalPairing d e ρ ρ' U where
  degreeMap := T
  characterMap :=
    { toFun := fun m ↦ m.val.comp S.symm.toAddMonoidHom
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  eval_eq m n hn := by simp [h n hn]

/-- The spatial isomorphism leaves the chosen degree map and its cutoff modulus intact. -/
@[simp]
theorem ofSpatialEquiv_degreeMap (T : PositiveDegreeMap d e) (S : Λ ≃+ Λ')
    (h : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n)) (U : Submodule R (Λ →+ R)) :
    (ofSpatialEquiv T S h U).degreeMap = T := (rfl)

/-- The target character evaluates on the inverse image of the spatial vector. -/
@[simp]
theorem ofSpatialEquiv_characterMap_apply (T : PositiveDegreeMap d e) (S : Λ ≃+ Λ')
    (h : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n)) {U : Submodule R (Λ →+ R)} (m : U) (v : Λ') :
    (ofSpatialEquiv T S h U).characterMap m v = m.val (S.symm v) := (rfl)

/-- A spatial equivalence transports characters into any compatible target submodule. -/
theorem ofSpatialEquiv_characterMap_mem (T : PositiveDegreeMap d e) (S : Λ ≃+ Λ')
    (h : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n)) {U : Submodule R (Λ →+ R)}
    {V : Submodule R (Λ' →+ R)} (hUV : ∀ m ∈ U, m.comp S.symm.toAddMonoidHom ∈ V)
    (m : U) : (ofSpatialEquiv T S h U).characterMap m ∈ V := by
  have he : (ofSpatialEquiv T S h U).characterMap m = m.val.comp S.symm.toAddMonoidHom := by
    ext
    simp
  rw [he]
  exact hUV m.val m.property

end TropicalPairing

end TauCeti
