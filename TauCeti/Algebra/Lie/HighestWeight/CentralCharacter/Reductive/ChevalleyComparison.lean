/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Reductive.Filtration
public import TauCeti.Algebra.Lie.Reductive.ChevalleyRestriction.Filtration

/-!
# The centre of a reductive enveloping algebra and the invariant polynomials

Let `L` be a finite-dimensional reductive Lie algebra over an algebraically closed field `K` of
characteristic zero, `H` a Cartan subalgebra of `[L, L]` and `b` a base of its root system. The
linear Harish-Chandra isomorphism `Z(U(L)) ≃ₐ[K] S(z(L)) ⊗ S(H)^W`
(`TauCeti.reductiveHarishChandraLinearIso b`) followed by the inverse of Chevalley's restriction
isomorphism `S(L)^L ≃ₐ[K] S(z(L)) ⊗ S(H)^W`
(`LieSubalgebra.reductiveLieChevalleyRestrictionIso H`) is an isomorphism of algebras

`Z(U(L)) ≃ₐ[K] S(L)^L`

from the centre to the invariant polynomials (`TauCeti.reductiveHarishChandraChevalleyIso b`). It
is the reductive counterpart of `TauCeti.harishChandraChevalleyIso`. It depends on the Cartan
subalgebra, the base and the translation by `-ρ` (with `ρ` extended by zero on `z(L)`) built into
the linear Harish-Chandra isomorphism; it is not the symmetrization map, which identifies
`S(L)^L` with the centre only linearly.

Both isomorphisms it is built from identify the PBW filtration of the centre, the total degree
filtration of `S(z(L)) ⊗ S(H)^W` and the degree filtration of `S(L)^L`
(`TauCeti.reductiveHarishChandraLinearIso_mem_tensorFiltration_iff`,
`LieSubalgebra.reductiveLieChevalleyRestrictionIso_mem_tensorFiltration_iff`), so this one
matches the PBW filtration of the centre with the degree filtration of the invariants.

## Main definitions

* `TauCeti.reductiveHarishChandraChevalleyIso b`: the isomorphism `Z(U(L)) ≃ₐ[K] S(L)^L`.

## Main results

* `TauCeti.reductiveCartanRestriction_reductiveHarishChandraChevalleyIso_apply`: the restriction
  to `z(L) × H` of the invariant attached to `z` is the linear Harish-Chandra isomorphism of `z`.
* `TauCeti.reductiveHarishChandraChevalleyIso_mem_wordFiltration_iff` and
  `TauCeti.reductiveHarishChandraChevalleyIso_mem_wordFiltrationPrevious_iff`: the isomorphism
  matches the PBW filtration of the centre with the degree filtration of `S(L)^L`; likewise
  `TauCeti.reductiveHarishChandraChevalleyIso_symm_mem_pbwFiltration_iff` and
  `TauCeti.reductiveHarishChandraChevalleyIso_symm_mem_pbwFiltrationPrevious_iff` for the inverse.
-/

public section

open scoped TensorProduct

namespace TauCeti

open LieAlgebra TauCeti.Algebra TauCeti.SymmetricAlgebra

universe u v

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  {L : Type v} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasCentralRadical K L]
  {H : LieSubalgebra K (derivedSeries K L 1)} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H (derivedSeries K L 1)]
  (b : (IsKilling.rootSystem H).Base)

local notation "U" => _root_.UniversalEnvelopingAlgebra K

/-- **The centre of a reductive enveloping algebra is isomorphic to the invariant polynomials**,
`Z(U(L)) ≃ₐ[K] S(L)^L`: the linear Harish-Chandra isomorphism `Z(U(L)) ≃ₐ[K] S(z(L)) ⊗ S(H)^W`
followed by the inverse of Chevalley's restriction isomorphism `S(L)^L ≃ₐ[K] S(z(L)) ⊗ S(H)^W`.
It depends on `H`, on the base `b` and on the translation by `-ρ`. -/
noncomputable def reductiveHarishChandraChevalleyIso :
    Subalgebra.center K (U L) ≃ₐ[K] lieInvariants K L L :=
  (reductiveHarishChandraLinearIso b).trans H.reductiveLieChevalleyRestrictionIso.symm

/-- The invariant attached to `z` is the inverse Chevalley restriction of the linear
Harish-Chandra isomorphism of `z`. -/
theorem reductiveHarishChandraChevalleyIso_apply (z : Subalgebra.center K (U L)) :
    reductiveHarishChandraChevalleyIso b z =
      H.reductiveLieChevalleyRestrictionIso.symm (reductiveHarishChandraLinearIso b z) :=
  (rfl)

/-- The Chevalley restriction isomorphism of the invariant attached to `z` is the linear
Harish-Chandra isomorphism of `z`. -/
@[simp]
theorem reductiveLieChevalleyRestrictionIso_reductiveHarishChandraChevalleyIso_apply
    (z : Subalgebra.center K (U L)) :
    H.reductiveLieChevalleyRestrictionIso (reductiveHarishChandraChevalleyIso b z) =
      reductiveHarishChandraLinearIso b z :=
  AlgEquiv.apply_symm_apply _ _

/-- **The restriction to `z(L) × H` of the invariant attached to `z` is the linear Harish-Chandra
isomorphism of `z`**, included in `S(z(L)) ⊗ S(H)`. -/
@[simp]
theorem reductiveCartanRestriction_reductiveHarishChandraChevalleyIso_apply
    (z : Subalgebra.center K (U L)) :
    reductiveCartanRestriction H
        (reductiveHarishChandraChevalleyIso b z : _root_.SymmetricAlgebra K L) =
      Algebra.TensorProduct.map (AlgHom.id K _) (linearInvariants H).val
        (reductiveHarishChandraLinearIso b z) := by
  rw [reductiveHarishChandraChevalleyIso_apply,
    LieSubalgebra.reductiveCartanRestriction_reductiveLieChevalleyRestrictionIso_symm_apply]

/-- The inverse isomorphism sends an invariant `p` to the central element whose linear
Harish-Chandra isomorphism is the Chevalley restriction of `p`. -/
@[simp]
theorem reductiveHarishChandraLinearIso_reductiveHarishChandraChevalleyIso_symm_apply
    (p : lieInvariants K L L) :
    reductiveHarishChandraLinearIso b ((reductiveHarishChandraChevalleyIso b).symm p) =
      H.reductiveLieChevalleyRestrictionIso p := by
  rw [← reductiveLieChevalleyRestrictionIso_reductiveHarishChandraChevalleyIso_apply b,
    AlgEquiv.apply_symm_apply]

/-! ### Degrees -/

/-- **The isomorphism `Z(U(L)) ≃ S(L)^L` preserves degrees**: a central element has PBW degree at
most `n` exactly when the corresponding invariant polynomial has degree at most `n`. -/
@[simp]
theorem reductiveHarishChandraChevalleyIso_mem_wordFiltration_iff {n : ℕ}
    {z : Subalgebra.center K (U L)} :
    (reductiveHarishChandraChevalleyIso b z : _root_.SymmetricAlgebra K L) ∈
        wordFiltration (_root_.SymmetricAlgebra.ι K L) n ↔
      (z : U L) ∈ UniversalEnvelopingAlgebra.pbwFiltration K L n := by
  rw [reductiveHarishChandraChevalleyIso_apply,
    LieSubalgebra.reductiveLieChevalleyRestrictionIso_symm_mem_wordFiltration_iff,
    reductiveHarishChandraLinearIso_mem_tensorFiltration_iff]

/-- **The isomorphism `Z(U(L)) ≃ S(L)^L` preserves strict degrees**: a central element has PBW
degree below `n` exactly when the corresponding invariant polynomial has degree below `n`. -/
@[simp]
theorem reductiveHarishChandraChevalleyIso_mem_wordFiltrationPrevious_iff {n : ℕ}
    {z : Subalgebra.center K (U L)} :
    (reductiveHarishChandraChevalleyIso b z : _root_.SymmetricAlgebra K L) ∈
        wordFiltrationPrevious (_root_.SymmetricAlgebra.ι K L) n ↔
      (z : U L) ∈ UniversalEnvelopingAlgebra.pbwFiltrationPrevious K L n := by
  cases n with
  | zero =>
      rw [wordFiltrationPrevious_zero, UniversalEnvelopingAlgebra.pbwFiltrationPrevious_zero,
        Submodule.mem_bot, Submodule.mem_bot, ZeroMemClass.coe_eq_zero,
        ZeroMemClass.coe_eq_zero,
        map_eq_zero_iff _ (reductiveHarishChandraChevalleyIso b).injective]
  | succ n =>
      rw [wordFiltrationPrevious_succ, UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ,
        reductiveHarishChandraChevalleyIso_mem_wordFiltration_iff]

/-- **The inverse isomorphism `S(L)^L ≃ Z(U(L))` preserves degrees**: an invariant polynomial has
degree at most `n` exactly when the corresponding central element has PBW degree at most `n`. -/
@[simp]
theorem reductiveHarishChandraChevalleyIso_symm_mem_pbwFiltration_iff {n : ℕ}
    (p : lieInvariants K L L) :
    (((reductiveHarishChandraChevalleyIso b).symm p : Subalgebra.center K (U L)) : U L) ∈
        UniversalEnvelopingAlgebra.pbwFiltration K L n ↔
      (p : _root_.SymmetricAlgebra K L) ∈ wordFiltration (_root_.SymmetricAlgebra.ι K L) n := by
  rw [← reductiveHarishChandraChevalleyIso_mem_wordFiltration_iff b, AlgEquiv.apply_symm_apply]

/-- **The inverse isomorphism `S(L)^L ≃ Z(U(L))` preserves strict degrees**: an invariant
polynomial has degree below `n` exactly when the corresponding central element has PBW degree
below `n`. -/
@[simp]
theorem reductiveHarishChandraChevalleyIso_symm_mem_pbwFiltrationPrevious_iff {n : ℕ}
    (p : lieInvariants K L L) :
    (((reductiveHarishChandraChevalleyIso b).symm p : Subalgebra.center K (U L)) : U L) ∈
        UniversalEnvelopingAlgebra.pbwFiltrationPrevious K L n ↔
      (p : _root_.SymmetricAlgebra K L) ∈
        wordFiltrationPrevious (_root_.SymmetricAlgebra.ι K L) n := by
  rw [← reductiveHarishChandraChevalleyIso_mem_wordFiltrationPrevious_iff b,
    AlgEquiv.apply_symm_apply]

end TauCeti
