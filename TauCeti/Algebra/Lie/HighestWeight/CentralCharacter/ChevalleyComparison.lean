/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Isomorphism
public import TauCeti.Algebra.Lie.HighestWeight.ChevalleyRestriction
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.Map
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Center.LeadingTerm
import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading

/-!
# The centre of the enveloping algebra and the invariant polynomials

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over an algebraically
closed field `K` of characteristic zero, `H` a Cartan subalgebra and `b` a base of its root system,
with Weyl vector `ρ`. The linear Harish-Chandra isomorphism `Z(U(L)) ≃ₐ[K] S(H)^W`
(`TauCeti.harishChandraLinearIso b`) followed by the inverse of Chevalley's restriction
isomorphism `S(L)^L ≃ₐ[K] S(H)^W` (`LieSubalgebra.lieChevalleyRestrictionIso H`) is an
isomorphism of algebras

`Z(U(L)) ≃ₐ[K] S(L)^L`

from the centre to the invariant polynomials (`TauCeti.harishChandraChevalleyIso b`). The
construction uses a base `b` and the translation by `-ρ`. For fixed `H`, the resulting isomorphism
is independent of `b` by `TauCeti.hcProjectionLinear_eq`. In contrast, symmetrization identifies
`S(L)^L` with the centre only linearly. The image of a central element `z` under the isomorphism
is the invariant polynomial whose restriction to `H` is the linear Harish-Chandra projection of
`z`. Evaluating this restriction at a weight `λ` gives the central character `χ_{λ - ρ}(z)`.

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
* `TauCeti.harishChandraChevalleyIso_symm_sub_pbwSymmetrizationMap_mem_pbwFiltrationPrevious`: the
  same for the inverse and any invariant of degree at most `n`, not necessarily homogeneous: the
  central element attached to `p` is its symmetrization up to PBW degree strictly less than `n`.
* `TauCeti.coe_decompose_harishChandraChevalleyIso_eq_centerPBWGradedInvariantIso` and
  `TauCeti.coe_decompose_harishChandraChevalleyIso_eq_centerPBWAssociatedGradedInvariantIso`: the
  isomorphism induces the canonical symbol identifications `Z_n / Z_{n-1} ≃ S^n(L)^L` and
  `gr Z(U(L)) ≃ₐ S(L)^L` on associated graded pieces.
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
the inverse of Chevalley's restriction isomorphism `S(L)^L ≃ₐ[K] S(H)^W`. The construction uses
`b` and the translation by `-ρ`, but for fixed `H` the isomorphism is independent of `b` by
`TauCeti.hcProjectionLinear_eq`. -/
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

/-- The inverse isomorphism is the inverse of the linear Harish-Chandra isomorphism after the
Chevalley restriction isomorphism. -/
theorem harishChandraChevalleyIso_symm_apply (p : lieInvariants K L L) :
    (harishChandraChevalleyIso b).symm p =
      (harishChandraLinearIso b).symm (H.lieChevalleyRestrictionIso p) :=
  (rfl)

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
  rw [UniversalEnvelopingAlgebra.pbwFiltrationPrevious_def]
  refine mem_wordFiltrationPrevious_iff_of_mem_wordFiltration_iff ?_ fun k ↦ ?_
  · rw [ZeroMemClass.coe_eq_zero, ZeroMemClass.coe_eq_zero,
      map_eq_zero_iff _ (harishChandraChevalleyIso b).injective]
  · rw [harishChandraChevalleyIso_mem_wordFiltration_iff,
      UniversalEnvelopingAlgebra.pbwFiltration_def]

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
  -- the restriction of `q` has degree below `n`
  rw [← hqq, ← LieSubalgebra.lieChevalleyRestrictionIso_mem_wordFiltrationPrevious_iff (H := H),
    LieSubalgebra.coe_lieChevalleyRestrictionIso_apply, hqq, map_sub,
    lieCartanRestriction_harishChandraChevalleyIso_apply]
  exact hcProjectionLinear_sub_lieCartanRestriction_mem_wordFiltrationPrevious b hn p hz

/-- The homogeneous case of
`TauCeti.harishChandraChevalleyIso_symm_sub_pbwSymmetrizationMap_mem_pbwFiltrationPrevious`. -/
private theorem harishChandraChevalleyIso_symm_sub_pbwSymmetrizationMap_of_mem_homogeneous
    {n : ℕ} (p : lieInvariants K L L)
    (hp : (p : _root_.SymmetricAlgebra K L) ∈ homogeneousSubmodule K L n) :
    (((harishChandraChevalleyIso b).symm p : Subalgebra.center K (U L)) : U L) -
        UniversalEnvelopingAlgebra.pbwSymmetrizationMap K L p ∈
      UniversalEnvelopingAlgebra.pbwFiltrationPrevious K L n := by
  have hn := IsUnit.natCast_factorial_of_algebra ℚ (A := K) n
  let z : Subalgebra.center K (U L) :=
    ⟨UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization K L n hn ⟨p, hp⟩,
      (UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization_mem_center_iff K L n hn).2
        p.property⟩
  have hz := harishChandraChevalleyIso_sub_mem_wordFiltrationPrevious b hn ⟨p, hp⟩ (z := z) rfl
  -- `Φ (z - Φ⁻¹ p) = Φ z - p` has degree below `n`, hence so does `z - Φ⁻¹ p`
  have hw := (harishChandraChevalleyIso_mem_wordFiltrationPrevious_iff b
    (z := z - (harishChandraChevalleyIso b).symm p)).1 (by
      rwa [map_sub, AlgEquiv.apply_symm_apply, Subalgebra.coe_sub])
  rw [UniversalEnvelopingAlgebra.pbwSymmetrizationMap_of_mem K L hp, ← neg_sub]
  exact neg_mem (by simpa [z] using hw)

/-- **The inverse isomorphism `S(L)^L ≃ Z(U(L))` is symmetrization up to lower degree**: for an
invariant polynomial `p` of degree at most `n`, the central element attached to `p` and the
symmetrization of `p` differ in PBW degree strictly less than `n`. -/
theorem harishChandraChevalleyIso_symm_sub_pbwSymmetrizationMap_mem_pbwFiltrationPrevious
    {n : ℕ} (p : lieInvariants K L L)
    (hp : (p : _root_.SymmetricAlgebra K L) ∈ wordFiltration (_root_.SymmetricAlgebra.ι K L) n) :
    (((harishChandraChevalleyIso b).symm p : Subalgebra.center K (U L)) : U L) -
        UniversalEnvelopingAlgebra.pbwSymmetrizationMap K L p ∈
      UniversalEnvelopingAlgebra.pbwFiltrationPrevious K L n := by
  induction n generalizing p with
  | zero =>
    -- an invariant of degree zero is its own constant term
    have h := sub_decompose_mem_wordFiltrationPrevious hp
    rw [wordFiltrationPrevious_zero, Submodule.mem_bot, sub_eq_zero] at h
    exact harishChandraChevalleyIso_symm_sub_pbwSymmetrizationMap_of_mem_homogeneous b p
      (h ▸ SetLike.coe_mem _)
  | succ n ih =>
    -- split off the top homogeneous component, which is again invariant
    let q : lieInvariants K L L := ⟨_, decompose_mem_lieInvariants p.property (n + 1)⟩
    have hpq := sub_decompose_mem_wordFiltrationPrevious hp
    rw [wordFiltrationPrevious_succ] at hpq
    have h₁ := ih (p - q) hpq
    have h₂ := harishChandraChevalleyIso_symm_sub_pbwSymmetrizationMap_of_mem_homogeneous b q
      (SetLike.coe_mem _)
    have h₁' := UniversalEnvelopingAlgebra.pbwFiltrationPrevious_le K L n h₁
    rw [← UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ] at h₁'
    have := add_mem h₁' h₂
    simpa only [map_sub, Subalgebra.coe_sub, sub_add_sub_comm, sub_add_cancel] using this

/-! ### The associated graded map -/

/-- **The isomorphism `Z(U(L)) ≃ S(L)^L` induces the symbol identification**: for a central
element `z` of PBW degree at most `n`, the invariant attached to `z` agrees up to degree below `n`
with the invariant attached to the class of `z` by `Z_n / Z_{n-1} ≃ S^n(L)^L`. -/
theorem harishChandraChevalleyIso_sub_centerPBWGradedInvariantIso_mem_wordFiltrationPrevious
    {n : ℕ} (hn : IsUnit (n.factorial : K))
    (z : UniversalEnvelopingAlgebra.centerPBWFiltration K L n) :
    (harishChandraChevalleyIso b z : _root_.SymmetricAlgebra K L) -
        UniversalEnvelopingAlgebra.centerPBWGradedInvariantIso K L n hn
          (Submodule.Quotient.mk z) ∈
      wordFiltrationPrevious (_root_.SymmetricAlgebra.ι K L) n :=
  UniversalEnvelopingAlgebra.sub_centerPBWGradedInvariantIso_mem_wordFiltrationPrevious
    (harishChandraChevalleyIso b).toLinearMap
    (fun hz ↦ (harishChandraChevalleyIso_mem_wordFiltrationPrevious_iff b).2 hz)
    (fun hn p _ hz ↦ harishChandraChevalleyIso_sub_mem_wordFiltrationPrevious b hn p hz) hn z

/-- **The degree-`n` component of the invariant attached to `z` is the symbol of `z`**: for a
central element `z` of PBW degree at most `n`, the degree-`n` homogeneous component of the invariant
attached to `z` is the invariant attached to the class of `z` by `Z_n / Z_{n-1} ≃ S^n(L)^L`. -/
theorem coe_decompose_harishChandraChevalleyIso_eq_centerPBWGradedInvariantIso {n : ℕ}
    (hn : IsUnit (n.factorial : K)) (z : UniversalEnvelopingAlgebra.centerPBWFiltration K L n) :
    (DirectSum.decompose (homogeneousSubmodule K L)
        (harishChandraChevalleyIso b z : _root_.SymmetricAlgebra K L) n :
          _root_.SymmetricAlgebra K L) =
      UniversalEnvelopingAlgebra.centerPBWGradedInvariantIso K L n hn (Submodule.Quotient.mk z) :=
  UniversalEnvelopingAlgebra.coe_decompose_eq_centerPBWGradedInvariantIso
    (harishChandraChevalleyIso b).toLinearMap
    (fun hz ↦ (harishChandraChevalleyIso_mem_wordFiltrationPrevious_iff b).2 hz)
    (fun hn p _ hz ↦ harishChandraChevalleyIso_sub_mem_wordFiltrationPrevious b hn p hz) hn z

/-- **The isomorphism `Z(U(L)) ≃ S(L)^L` induces the canonical isomorphism
`gr Z(U(L)) ≃ₐ S(L)^L`**: for a central element `z` of PBW degree at most `n`, the degree-`n`
homogeneous component of the invariant attached to `z` is the image of the symbol of `z` under
`TauCeti.UniversalEnvelopingAlgebra.centerPBWAssociatedGradedInvariantIso`. -/
theorem coe_decompose_harishChandraChevalleyIso_eq_centerPBWAssociatedGradedInvariantIso
    {n : ℕ} (z : UniversalEnvelopingAlgebra.centerPBWFiltration K L n) :
    (DirectSum.decompose (homogeneousSubmodule K L)
        (harishChandraChevalleyIso b z : _root_.SymmetricAlgebra K L) n :
          _root_.SymmetricAlgebra K L) =
      UniversalEnvelopingAlgebra.centerPBWAssociatedGradedInvariantIso L
        (fun n ↦ IsUnit.natCast_factorial_of_algebra ℚ n)
        ⟨UniversalEnvelopingAlgebra.centerPBWSymbol K L n (Submodule.Quotient.mk z),
          UniversalEnvelopingAlgebra.centerPBWSymbol_mem K L n (Submodule.Quotient.mk z)⟩ :=
  UniversalEnvelopingAlgebra.coe_decompose_eq_centerPBWAssociatedGradedInvariantIso
    (harishChandraChevalleyIso b).toLinearMap
    (fun hz ↦ (harishChandraChevalleyIso_mem_wordFiltrationPrevious_iff b).2 hz)
    (fun hn p _ hz ↦ harishChandraChevalleyIso_sub_mem_wordFiltrationPrevious b hn p hz) _ z

end TauCeti
