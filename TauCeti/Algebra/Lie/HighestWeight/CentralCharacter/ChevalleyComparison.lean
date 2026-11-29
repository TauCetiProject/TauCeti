/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Isomorphism
public import TauCeti.Algebra.Lie.HighestWeight.ChevalleyRestriction

/-!
# The centre of the enveloping algebra and the invariant polynomials

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over an algebraically
closed field `K` of characteristic zero, `H` a Cartan subalgebra and `b` a base of its root system,
with Weyl vector `ρ`. The linear Harish-Chandra isomorphism `Z(U(L)) ≃ₐ[K] S(H)^W`
(`TauCeti.harishChandraLinearIso b`) followed by the inverse of Chevalley's restriction
isomorphism `S(L)^L ≃ₐ[K] S(H)^W` (`LieSubalgebra.lieChevalleyRestrictionIso H`) is an
isomorphism of algebras

`Z(U(L)) ≃ₐ[K] S(L)^L`

from the centre to the invariant polynomials (`TauCeti.harishChandraChevalleyIso b`). It depends
on the Cartan subalgebra, the base and the translation by `-ρ` built into the linear
Harish-Chandra isomorphism; it is not the symmetrization map, which identifies `S(L)^L` with the
centre only linearly. Its value at a central element `z` is the invariant polynomial whose
restriction to `H` is the linear Harish-Chandra projection of `z`, so its restriction evaluated at
a weight `λ` is the central character `χ_{λ - ρ}(z)`.

## Main definitions

* `TauCeti.harishChandraChevalleyIso b`: the isomorphism `Z(U(L)) ≃ₐ[K] S(L)^L`.

## Main results

* `TauCeti.lieCartanRestriction_harishChandraChevalleyIso_apply`: the restriction to `H` of the
  invariant attached to `z` is the linear Harish-Chandra projection of `z`; with
  `TauCeti.lift_hcProjectionLinear`, its value at `λ` is the central character `χ_{λ - ρ}(z)`.
* `TauCeti.hcProjectionLinear_harishChandraChevalleyIso_symm_apply`: the inverse sends an
  invariant `p` to the central element whose linear Harish-Chandra projection is the restriction
  of `p`.
* `TauCeti.harishChandraChevalleyIso_mem_wordFiltration_iff` and
  `TauCeti.harishChandraChevalleyIso_mem_wordFiltrationPrevious_iff`: the isomorphism matches the
  PBW filtration of the centre with the degree filtration of `S(L)^L`; likewise
  `TauCeti.harishChandraChevalleyIso_symm_mem_pbwFiltration_iff` and
  `TauCeti.harishChandraChevalleyIso_symm_mem_pbwFiltrationPrevious_iff` for the inverse.
* `TauCeti.harishChandraChevalleyIso_sub_mem_wordFiltrationPrevious`: on the symmetrization of a
  homogeneous invariant `p` of degree `n`, the isomorphism returns `p` up to degree strictly less
  than `n`. So the isomorphism induces the symbol map on associated graded pieces.
-/

public section

namespace TauCeti

open LieAlgebra TauCeti.Algebra TauCeti.SymmetricAlgebra

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L]
  [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (b : (IsKilling.rootSystem H).Base)

local notation "U" => _root_.UniversalEnvelopingAlgebra K

/-- **The centre of the enveloping algebra is isomorphic to the invariant polynomials**,
`Z(U(L)) ≃ₐ[K] S(L)^L`: the linear Harish-Chandra isomorphism `Z(U(L)) ≃ₐ[K] S(H)^W` followed by
the inverse of Chevalley's restriction isomorphism `S(L)^L ≃ₐ[K] S(H)^W`. It depends on `H`, on
the base `b` and on the translation by `-ρ`. -/
noncomputable def harishChandraChevalleyIso :
    Subalgebra.center K (U L) ≃ₐ[K] lieInvariants K L L :=
  (harishChandraLinearIso b).trans H.lieChevalleyRestrictionIso.symm

/-- The Chevalley isomorphism of the invariant attached to `z` is the linear Harish-Chandra
isomorphism of `z`. -/
@[simp]
theorem lieChevalleyRestrictionIso_harishChandraChevalleyIso_apply
    (z : Subalgebra.center K (U L)) :
    H.lieChevalleyRestrictionIso (harishChandraChevalleyIso b z) = harishChandraLinearIso b z :=
  AlgEquiv.apply_symm_apply _ _

/-- **The restriction to `H` of the invariant attached to `z` is the linear Harish-Chandra
projection of `z`.** -/
@[simp]
theorem lieCartanRestriction_harishChandraChevalleyIso_apply (z : Subalgebra.center K (U L)) :
    lieCartanRestriction H (harishChandraChevalleyIso b z : _root_.SymmetricAlgebra K L) =
      hcProjectionLinear b z := by
  rw [← LieSubalgebra.coe_lieChevalleyRestrictionIso_apply,
    lieChevalleyRestrictionIso_harishChandraChevalleyIso_apply, coe_harishChandraLinearIso_apply]

/-- **The inverse isomorphism** sends an invariant `p` to the central element whose linear
Harish-Chandra projection is the restriction of `p` to `H`. -/
@[simp]
theorem hcProjectionLinear_harishChandraChevalleyIso_symm_apply (p : lieInvariants K L L) :
    hcProjectionLinear b ((harishChandraChevalleyIso b).symm p) =
      lieCartanRestriction H (p : _root_.SymmetricAlgebra K L) := by
  rw [harishChandraChevalleyIso, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm,
    hcProjectionLinear_harishChandraLinearIso_symm_apply,
    LieSubalgebra.coe_lieChevalleyRestrictionIso_apply]

/-! ### Degrees -/

/-- **The isomorphism `Z(U(L)) ≃ S(L)^L` preserves degrees**: a central element has PBW degree at
most `n` exactly when the corresponding invariant polynomial has degree at most `n`. -/
@[simp]
theorem harishChandraChevalleyIso_mem_wordFiltration_iff {n : ℕ}
    {z : Subalgebra.center K (U L)} :
    (harishChandraChevalleyIso b z : _root_.SymmetricAlgebra K L) ∈
        wordFiltration (_root_.SymmetricAlgebra.ι K L) n ↔
      (z : U L) ∈ UniversalEnvelopingAlgebra.pbwFiltration K L n := by
  rw [← LieSubalgebra.lieChevalleyRestrictionIso_mem_wordFiltration_iff (H := H),
    lieChevalleyRestrictionIso_harishChandraChevalleyIso_apply, coe_harishChandraLinearIso_apply,
    hcProjectionLinear_mem_wordFiltration_iff]

/-- **The isomorphism `Z(U(L)) ≃ S(L)^L` preserves strict degrees**: a central element has PBW
degree below `n` exactly when the corresponding invariant polynomial has degree below `n`. -/
@[simp]
theorem harishChandraChevalleyIso_mem_wordFiltrationPrevious_iff {n : ℕ}
    {z : Subalgebra.center K (U L)} :
    (harishChandraChevalleyIso b z : _root_.SymmetricAlgebra K L) ∈
        wordFiltrationPrevious (_root_.SymmetricAlgebra.ι K L) n ↔
      (z : U L) ∈ UniversalEnvelopingAlgebra.pbwFiltrationPrevious K L n := by
  cases n with
  | zero =>
      rw [wordFiltrationPrevious_zero, UniversalEnvelopingAlgebra.pbwFiltrationPrevious_zero,
        Submodule.mem_bot, Submodule.mem_bot, ZeroMemClass.coe_eq_zero,
        ZeroMemClass.coe_eq_zero, map_eq_zero_iff _ (harishChandraChevalleyIso b).injective]
  | succ n =>
      rw [wordFiltrationPrevious_succ, UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ,
        harishChandraChevalleyIso_mem_wordFiltration_iff]

/-- **The inverse isomorphism `S(L)^L ≃ Z(U(L))` preserves degrees**: an invariant polynomial has
degree at most `n` exactly when the corresponding central element has PBW degree at most `n`. -/
@[simp]
theorem harishChandraChevalleyIso_symm_mem_pbwFiltration_iff {n : ℕ} (p : lieInvariants K L L) :
    (((harishChandraChevalleyIso b).symm p : Subalgebra.center K (U L)) : U L) ∈
        UniversalEnvelopingAlgebra.pbwFiltration K L n ↔
      (p : _root_.SymmetricAlgebra K L) ∈ wordFiltration (_root_.SymmetricAlgebra.ι K L) n := by
  rw [← harishChandraChevalleyIso_mem_wordFiltration_iff b, AlgEquiv.apply_symm_apply]

/-- **The inverse isomorphism `S(L)^L ≃ Z(U(L))` preserves strict degrees**: an invariant
polynomial has degree below `n` exactly when the corresponding central element has PBW degree
below `n`. -/
@[simp]
theorem harishChandraChevalleyIso_symm_mem_pbwFiltrationPrevious_iff {n : ℕ}
    (p : lieInvariants K L L) :
    (((harishChandraChevalleyIso b).symm p : Subalgebra.center K (U L)) : U L) ∈
        UniversalEnvelopingAlgebra.pbwFiltrationPrevious K L n ↔
      (p : _root_.SymmetricAlgebra K L) ∈
        wordFiltrationPrevious (_root_.SymmetricAlgebra.ι K L) n := by
  rw [← harishChandraChevalleyIso_mem_wordFiltrationPrevious_iff b, AlgEquiv.apply_symm_apply]

/-- **The leading term of the isomorphism `Z(U(L)) ≃ S(L)^L` is the symbol**: if the central
element `z` is the PBW symmetrization of `p`, homogeneous of degree `n` (such a `p` is a Lie
invariant, by `TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization_mem_center_iff`),
then the invariant attached to `z` agrees with `p` up to degree strictly less than `n`. -/
theorem harishChandraChevalleyIso_sub_mem_wordFiltrationPrevious {n : ℕ}
    (hn : IsUnit (n.factorial : K)) (p : homogeneousSubmodule K L n)
    {z : Subalgebra.center K (U L)}
    (hz : (z : U L) = UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization K L n hn p) :
    (harishChandraChevalleyIso b z : _root_.SymmetricAlgebra K L) - p ∈
      wordFiltrationPrevious (_root_.SymmetricAlgebra.ι K L) n := by
  have hp : (p : _root_.SymmetricAlgebra K L) ∈ lieInvariants K L L := by
    rw [← UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization_mem_center_iff K L n hn, ← hz]
    exact z.property
  set q : lieInvariants K L L := harishChandraChevalleyIso b z - ⟨p, hp⟩
  have hqq : (q : _root_.SymmetricAlgebra K L) =
      (harishChandraChevalleyIso b z : _root_.SymmetricAlgebra K L) - p :=
    Subalgebra.coe_sub _ _
  rw [← hqq]
  -- the restriction of `q` has degree below `n`
  have hres : lieCartanRestriction H (q : _root_.SymmetricAlgebra K L) ∈
      wordFiltrationPrevious (_root_.SymmetricAlgebra.ι K H) n := by
    rw [hqq, map_sub, lieCartanRestriction_harishChandraChevalleyIso_apply]
    exact hcProjectionLinear_sub_lieCartanRestriction_mem_wordFiltrationPrevious b hn p hz
  cases n with
  | zero =>
      rw [wordFiltrationPrevious_zero, Submodule.mem_bot] at hres ⊢
      exact H.lieCartanRestriction_injOn_lieInvariants q.property (zero_mem _)
        (by rw [hres, map_zero])
  | succ n =>
      rw [wordFiltrationPrevious_succ] at hres ⊢
      rw [← LieSubalgebra.lieChevalleyRestrictionIso_mem_wordFiltration_iff (H := H),
        LieSubalgebra.coe_lieChevalleyRestrictionIso_apply]
      exact hres

end TauCeti
