/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TropicalVertex.Pairing.Map
public import TauCeti.Algebra.Lie.TropicalVertex.Action
public import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Tropical pairings and monomial coefficient algebras

A tropical pairing transports the action on monoid algebras if character evaluations agree on
all coefficient exponents. This condition includes exponents outside the positive monoid, which
can occur in Laurent coefficients. The coefficient map sends a monomial to the monomial of its
image degree, with the original scalar coefficient.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Algebra/Lie/Logarithmic/Pairing/Coefficient.lean` at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

noncomputable section

open scoped DirectSum

namespace TauCeti

open TropicalVertex AddMonoidAlgebra

variable {R Γ Λ Γ' Λ' : Type*}
  [AddCommMonoid Γ] [AddCommMonoid Λ] [AddCommMonoid Γ'] [AddCommMonoid Λ']
  {Q : AddSubmonoid Γ} {Q' : AddSubmonoid Γ'}

namespace TropicalPairing

variable {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}
  [CommRing R] {U : Submodule R (Λ →+ R)} (P : TropicalPairing d e ρ ρ' U)
  (hT : Q.map P.degreeMap.toAddMonoidHom ≤ Q') (hQ : d.monoid ≤ Q) (hQ' : e.monoid ≤ Q')

private theorem mapDomainAddSubmonoidAlgHom_action_restrictedSingle [DecidableEq Γ]
  (heval : ∀ (m : U) (q : Q), P.characterMap m (ρ' (P.degreeMap q.val)) = m.val (ρ q.val)) (n : Γ)
    (m : restrictedCharacters d ρ U n) (a : R[Q]) :
    mapDomainAddSubmonoidAlgHom R P.degreeMap.toAddMonoidHom hT
        (action d ρ Q hQ (restrictedSingle d ρ U n m).val a) =
      action e ρ' Q' hQ' (P.gradedLieHom (restrictedSingle d ρ U n m))
        (mapDomainAddSubmonoidAlgHom R P.degreeMap.toAddMonoidHom hT a) := by
  rw [coe_restrictedSingle, gradedLieHom_restrictedSingle]
  by_cases hn : n ∈ d.monoid
  swap
  · simp [restrictedCharacter_eq_zero_of_notMem_or_degree_eq_zero d ρ U (Or.inl hn) m]
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single q r =>
    simp only [mapDomainAddSubmonoidAlgHom_single, action_single_apply d ρ Q hQ (hQ hn),
      action_single_apply e ρ' Q' hQ' (hQ' (P.degreeMap.map_mem hn)), coe_mapCharacter, heval]
    refine congrArg (fun p : Q' ↦ AddMonoidAlgebra.single p _) (Subtype.ext ?_)
    simp only [AddSubmonoid.coe_add, AddMonoidHom.map_add]

/-- If evaluation is preserved on the coefficient monoid, the monomial map of the pairing's degree
map intertwines the logarithmic actions before completion. -/
theorem mapDomainAddSubmonoidAlgHom_action [DecidableEq Γ]
  (heval : ∀ (m : U) (q : Q), P.characterMap m (ρ' (P.degreeMap q.val)) = m.val (ρ q.val))
    (x : characterSubalgebra d ρ U) (a : R[Q]) :
    mapDomainAddSubmonoidAlgHom R P.degreeMap.toAddMonoidHom hT (action d ρ Q hQ x.val a) =
      action e ρ' Q' hQ' (P.gradedLieHom x)
        (mapDomainAddSubmonoidAlgHom R P.degreeMap.toAddMonoidHom hT a) := by
  induction x using characterSubalgebra_induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single n m => exact P.mapDomainAddSubmonoidAlgHom_action_restrictedSingle hT hQ hQ' heval n m a

end TropicalPairing

end TauCeti
