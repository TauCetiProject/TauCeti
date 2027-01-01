/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TropicalVertex.Pairing.CoeffMap
public import TauCeti.Algebra.Lie.TropicalVertex.Action
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
public import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Tropical pairings and monomial coefficient algebras

A tropical pairing transports the action on monoid algebras if character evaluations agree on
all coefficient exponents. This condition includes exponents outside the positive monoid, which
can occur in Laurent coefficients. The coefficient map sends a monomial to the monomial of its
image degree, with the original scalar coefficient.

More generally, for a ring homomorphism `φ : R →+* R'` and a multiplicative map `χ` on the
coefficient monoid, the map `r z^q ↦ φ(r) χ(q) z^{T q}` of coefficient algebras intertwines the
actions with the map of transported characters underlying `TauCeti.TropicalPairing.coeffMap`.
It is `AddMonoidAlgebra.mapRingHom` along `φ`, followed by the twist
`AddMonoidAlgebra.charTwistAlgHom` by `χ` and the monomial map
`AddMonoidAlgebra.mapDomainAddSubmonoidAlgHom` of `T`. The untwisted statement is the case of the
identity and the trivial character.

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

/-- If evaluation is preserved on the coefficient monoid, the map of transported characters
intertwines the tropical vertex actions with the map `r z^q ↦ φ(r) χ(q) z^{T q}` of coefficient
algebras. -/
theorem mapDomainAddSubmonoidAlgHom_charTwistAlgHom_mapRingHom_action [DecidableEq Γ]
    {R' : Type*} [CommRing R'] (φ : R →+* R') (χ : Multiplicative Q →* R')
    (heval : ∀ (m : U) (q : Q), P.characterMap m (ρ' (P.degreeMap q.val)) = m.val (ρ q.val))
    (x : characterSubalgebra d ρ U) (a : R[Q]) :
    mapDomainAddSubmonoidAlgHom R' P.degreeMap.toAddMonoidHom hT
        (charTwistAlgHom χ (mapRingHom Q φ (action d ρ Q hQ x.val a))) =
      action e ρ' Q' hQ'
        (liftAddHom P.degreeMap
          (P.coeffCharacter φ (χ.comp (AddSubmonoid.inclusion hQ).toMultiplicative)) x)
        (mapDomainAddSubmonoidAlgHom R' P.degreeMap.toAddMonoidHom hT
          (charTwistAlgHom χ (mapRingHom Q φ a))) := by
  induction x using characterSubalgebra_induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single n m =>
    rw [coe_restrictedSingle, liftAddHom_restrictedSingle]
    by_cases hn : n ∈ d.monoid
    swap
    · simp [restrictedCharacter_eq_zero_of_notMem_or_degree_eq_zero d ρ U (Or.inl hn) m]
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single q r =>
      simp only [action_single_apply d ρ Q hQ (hQ hn), mapRingHom_single,
        charTwistAlgHom_single, mapDomainAddSubmonoidAlgHom_single,
        action_single_apply e ρ' Q' hQ' (hQ' (P.degreeMap.map_mem hn)),
        coe_coeffCharacter P φ _ hn]
      congr 1
      · exact Subtype.ext (by simp)
      · simp only [heval, ofAdd_add, map_mul, MonoidHom.coe_comp, Function.comp_apply,
          AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, AddMonoidHom.smul_apply,
          AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
          smul_eq_mul]
        rw [show AddSubmonoid.inclusion hQ ⟨n, hn⟩ = ⟨n, hQ hn⟩ from
          Subtype.ext (AddSubmonoid.coe_inclusion hQ _)]
        ring

/-- If evaluation is preserved on the coefficient monoid, the monomial map of the pairing's degree
map intertwines the logarithmic actions before completion. -/
theorem mapDomainAddSubmonoidAlgHom_action [DecidableEq Γ]
  (heval : ∀ (m : U) (q : Q), P.characterMap m (ρ' (P.degreeMap q.val)) = m.val (ρ q.val))
    (x : characterSubalgebra d ρ U) (a : R[Q]) :
    mapDomainAddSubmonoidAlgHom R P.degreeMap.toAddMonoidHom hT (action d ρ Q hQ x.val a) =
      action e ρ' Q' hQ' (P.gradedLieHom x)
        (mapDomainAddSubmonoidAlgHom R P.degreeMap.toAddMonoidHom hT a) := by
  simpa only [mapRingHom_id, charTwistAlgHom_one, MonoidHom.one_comp, RingHom.id_apply,
    AlgHom.id_apply, liftAddHom_coeffCharacter_id_one] using
    P.mapDomainAddSubmonoidAlgHom_charTwistAlgHom_mapRingHom_action hT hQ hQ' (RingHom.id R) 1
      heval x a

end TropicalPairing

end TauCeti
