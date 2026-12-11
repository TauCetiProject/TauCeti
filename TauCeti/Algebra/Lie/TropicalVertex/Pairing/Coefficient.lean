/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TropicalVertex.Pairing.Map
public import TauCeti.Algebra.Lie.TropicalVertex.Action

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

namespace TauCeti.TropicalPairing

open TropicalVertex AddMonoidAlgebra

variable {R Γ Λ Γ' Λ' : Type*}
  [AddCommMonoid Γ] [AddCommMonoid Λ] [AddCommMonoid Γ'] [AddCommMonoid Λ']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}
  {Q : AddSubmonoid Γ} {Q' : AddSubmonoid Γ'}

section CoefficientMap

variable [CommSemiring R] {U : Submodule R (Λ →+ R)} (P : TropicalPairing d e ρ ρ' U)
  (hT : Q.map P.degreeMap.toAddMonoidHom ≤ Q')

/-- The coefficient algebra map induced by the pairing's degree map between coefficient monoids. -/
def mapMonoidAlgebra : R[Q] →ₐ[R] R[Q'] :=
  mapDomainAlgHom R R ((P.degreeMap.toAddMonoidHom.comp Q.subtype).codRestrict Q'
    fun q ↦ (AddSubmonoid.map_le_iff_le_comap.mp hT) q.property)

/-- The coefficient map is the monoid-algebra map of the degree map restricted to the
coefficient monoids. -/
theorem mapMonoidAlgebra_def :
    P.mapMonoidAlgebra hT =
      mapDomainAlgHom R R ((P.degreeMap.toAddMonoidHom.comp Q.subtype).codRestrict Q'
        fun q ↦ (AddSubmonoid.map_le_iff_le_comap.mp hT) q.property) := (rfl)

/-- The coefficient algebra map sends a monomial to the image exponent with the same scalar. -/
@[simp]
theorem mapMonoidAlgebra_single (q : Q) (r : R) :
    P.mapMonoidAlgebra hT (AddMonoidAlgebra.single q r) =
      AddMonoidAlgebra.single
        (⟨P.degreeMap q.val, (AddSubmonoid.map_le_iff_le_comap.mp hT) q.property⟩ : Q') r := by
  simp only [mapMonoidAlgebra, AddMonoidAlgebra.mapDomainAlgHom_apply, mapDomain_single]
  -- The codomain restriction of the composed degree map packages exactly this subtype.
  rfl

end CoefficientMap

variable [CommRing R] {U : Submodule R (Λ →+ R)} (P : TropicalPairing d e ρ ρ' U)
  (hT : Q.map P.degreeMap.toAddMonoidHom ≤ Q') (hQ : d.monoid ≤ Q) (hQ' : e.monoid ≤ Q')

private theorem mapMonoidAlgebra_action_restrictedSingle [DecidableEq Γ]
  (heval : ∀ (m : U) (q : Q), P.characterMap m (ρ' (P.degreeMap q.val)) = m.val (ρ q.val)) (n : Γ)
    (m : restrictedCharacters d ρ U n) (a : R[Q]) :
    P.mapMonoidAlgebra hT (action d ρ Q hQ (restrictedSingle d ρ U n m).val a) =
      action e ρ' Q' hQ' (P.gradedLieHom (restrictedSingle d ρ U n m))
        (P.mapMonoidAlgebra hT a) := by
  rw [coe_restrictedSingle, gradedLieHom_restrictedSingle]
  by_cases hn : n ∈ d.monoid
  swap
  · have hm : m = 0 := Subtype.ext
      (character_eq_zero_of_notMem_or_degree_eq_zero d ρ (Or.inl hn) m.val)
    simp [hm]
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single q r =>
    simp only [mapMonoidAlgebra_single, action_single_apply d ρ Q hQ (hQ hn),
      action_single_apply e ρ' Q' hQ' (hQ' (P.degreeMap.map_mem hn)), coe_mapCharacter, heval]
    refine congrArg (fun p : Q' ↦ AddMonoidAlgebra.single p _) (Subtype.ext ?_)
    simp only [AddSubmonoid.coe_add, P.degreeMap.map_add]

/-- If evaluation is preserved on the coefficient monoid, its monomial map intertwines the
logarithmic actions before completion. -/
theorem mapMonoidAlgebra_action [DecidableEq Γ]
  (heval : ∀ (m : U) (q : Q), P.characterMap m (ρ' (P.degreeMap q.val)) = m.val (ρ q.val))
    (x : characterSubalgebra d ρ U) (a : R[Q]) :
    P.mapMonoidAlgebra hT (action d ρ Q hQ x.val a) =
      action e ρ' Q' hQ' (P.gradedLieHom x) (P.mapMonoidAlgebra hT a) := by
  induction x using DirectSum.Decomposition.inductionOn (restrictedGrading d ρ U) with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | @homogeneous n x =>
    obtain ⟨m, hm⟩ := (mem_restrictedGrading_iff d ρ U).mp x.property
    rw [← hm]
    exact P.mapMonoidAlgebra_action_restrictedSingle hT hQ hQ' heval n m a

end TauCeti.TropicalPairing
