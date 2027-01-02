/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Reductive.Filtration
public import TauCeti.Algebra.Lie.Reductive.ChevalleyRestriction.Filtration
public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.ChevalleyComparison
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.Product
import TauCeti.LinearAlgebra.SymmetricAlgebra.DegreeFiltration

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
is the reductive counterpart of `TauCeti.harishChandraChevalleyIso`. The construction uses a base
`b` and the translation by `-ρ`, extending `ρ` by zero on `z(L)`. For fixed `H`, the isomorphism is
independent of `b` by `TauCeti.hcProjectionLinear_eq` on the derived algebra. The factor
`S(z(L))` is unchanged. In contrast, symmetrization identifies `S(L)^L` with the centre only
linearly.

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
* `reductiveHarishChandraChevalleyIso_symm_sub_pbwSymmetrizationMap_mem_pbwFiltrationPrevious`:
  the central element attached to an invariant `p` of degree at most `n` is the symmetrization of
  `p` up to PBW degree strictly less than `n`.
* `TauCeti.reductiveHarishChandraChevalleyIso_sub_mem_wordFiltrationPrevious`: on the
  symmetrization of a homogeneous invariant `p` of degree `n`, the isomorphism returns `p` up to
  degree strictly less than `n`. So the isomorphism induces the symbol map on associated graded
  pieces, as in the semisimple case
  (`TauCeti.harishChandraChevalleyIso_sub_mem_wordFiltrationPrevious`).
* `TauCeti.coe_decompose_reductiveHarishChandraChevalleyIso_eq_centerPBWGradedInvariantIso` and
  `coe_decompose_reductiveHarishChandraChevalleyIso_eq_centerPBWAssociatedGradedInvariantIso`: the
  isomorphism induces the canonical symbol identifications `Z_n / Z_{n-1} ≃ S^n(L)^L` and
  `gr Z(U(L)) ≃ₐ S(L)^L` on associated graded pieces.

The leading term is computed on the inverse. Through the splittings
`S(L)^L ≃ S(z(L)) ⊗ S([L, L])^{[L, L]}` and `Z(U(L)) ≃ Sym(z(L)) ⊗ Z(U([L, L]))`, the inverse sends
`a ⊗ q` to the product of `a`, read in `U(z(L))`, and of the central element of `U([L, L])`
attached to `q` by the semisimple isomorphism
(`TauCeti.coe_reductiveHarishChandraChevalleyIso_symm_reductiveLieInvariantsEquiv_symm_tmul`).
For the abelian `z(L)` symmetrization is `S(z(L)) ≃ U(z(L))`
(`TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrizationMap_eq_symmetricAlgebraEquiv`), for `[L, L]`
the semisimple inverse is symmetrization up to lower degree
(`TauCeti.harishChandraChevalleyIso_symm_sub_pbwSymmetrizationMap_mem_pbwFiltrationPrevious`), and
symmetrization is natural and multiplicative up to lower degree
(`TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrizationMap_mul_sub_mem_pbwFiltrationPrevious`).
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
local notation "SZ" => _root_.SymmetricAlgebra K (center K L)

/-- **The centre of a reductive enveloping algebra is isomorphic to the invariant polynomials**,
`Z(U(L)) ≃ₐ[K] S(L)^L`: the linear Harish-Chandra isomorphism `Z(U(L)) ≃ₐ[K] S(z(L)) ⊗ S(H)^W`
followed by the inverse of Chevalley's restriction isomorphism `S(L)^L ≃ₐ[K] S(z(L)) ⊗ S(H)^W`.
The construction uses `b` and the translation by `-ρ`. For fixed `H` the isomorphism is
independent of `b` by `TauCeti.hcProjectionLinear_eq` on the derived algebra. -/
noncomputable def reductiveHarishChandraChevalleyIso :
    Subalgebra.center K (U L) ≃ₐ[K] lieInvariants K L L :=
  (reductiveHarishChandraLinearIso b).trans H.reductiveLieChevalleyRestrictionIso.symm

/-- The invariant attached to `z` is the inverse Chevalley restriction of the linear
Harish-Chandra isomorphism of `z`. -/
theorem reductiveHarishChandraChevalleyIso_apply (z : Subalgebra.center K (U L)) :
    reductiveHarishChandraChevalleyIso b z =
      H.reductiveLieChevalleyRestrictionIso.symm (reductiveHarishChandraLinearIso b z) :=
  (rfl)

/-- The inverse isomorphism is the inverse of the linear Harish-Chandra isomorphism after the
Chevalley restriction isomorphism. -/
theorem reductiveHarishChandraChevalleyIso_symm_apply (p : lieInvariants K L L) :
    (reductiveHarishChandraChevalleyIso b).symm p =
      (reductiveHarishChandraLinearIso b).symm (H.reductiveLieChevalleyRestrictionIso p) :=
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
  rw [UniversalEnvelopingAlgebra.pbwFiltrationPrevious_def]
  refine mem_wordFiltrationPrevious_iff_of_mem_wordFiltration_iff ?_ fun k ↦ ?_
  · rw [ZeroMemClass.coe_eq_zero, ZeroMemClass.coe_eq_zero,
      map_eq_zero_iff _ (reductiveHarishChandraChevalleyIso b).injective]
  · rw [reductiveHarishChandraChevalleyIso_mem_wordFiltration_iff,
      UniversalEnvelopingAlgebra.pbwFiltration_def]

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

/-! ### The leading term -/

/-- The inverse isomorphism on the invariant `a * q` corresponding to `a ⊗ q`, for `a ∈ S(z(L))`
and `q ∈ S([L, L])^{[L, L]}`: the product of `a`, read in `U(z(L))`, and of the central element of
`U([L, L])` attached to `q` by the semisimple isomorphism `TauCeti.harishChandraChevalleyIso`. -/
theorem coe_reductiveHarishChandraChevalleyIso_symm_reductiveLieInvariantsEquiv_symm_tmul
    (a : SZ) (q : lieInvariants K (derivedSeries K L 1) (derivedSeries K L 1)) :
    (((reductiveHarishChandraChevalleyIso b).symm
        ((reductiveLieInvariantsEquiv K L).symm (a ⊗ₜ[K] q)) : Subalgebra.center K (U L)) : U L) =
      UniversalEnvelopingAlgebra.map K (center K L).incl
          (UniversalEnvelopingAlgebra.symmetricAlgebraEquiv K (center K L) a) *
        UniversalEnvelopingAlgebra.map K (derivedSeries K L 1).incl
          ((harishChandraChevalleyIso b).symm q : U (derivedSeries K L 1)) := by
  simp [reductiveHarishChandraChevalleyIso_symm_apply,
    LieSubalgebra.reductiveLieChevalleyRestrictionIso_apply,
    reductiveHarishChandraLinearIso_symm_tmul, harishChandraChevalleyIso_symm_apply]

/-- The pure-tensor case of the next theorem, that the inverse isomorphism is symmetrization up to
lower degree: the invariant `a * q`, for `a ∈ S(z(L))` of degree at most `i` and
`q ∈ S([L, L])^{[L, L]}` of degree at most `j`. -/
private theorem reductiveHarishChandraChevalleyIso_symm_tmul_sub_mem {i j : ℕ} {a : SZ}
    (ha : a ∈ wordFiltration (_root_.SymmetricAlgebra.ι K (center K L)) i)
    {q : lieInvariants K (derivedSeries K L 1) (derivedSeries K L 1)}
    (hq : (q : _root_.SymmetricAlgebra K (derivedSeries K L 1)) ∈
      wordFiltration (_root_.SymmetricAlgebra.ι K (derivedSeries K L 1)) j) :
    (((reductiveHarishChandraChevalleyIso b).symm
        ((reductiveLieInvariantsEquiv K L).symm (a ⊗ₜ[K] q)) : Subalgebra.center K (U L)) : U L) -
        UniversalEnvelopingAlgebra.pbwSymmetrizationMap K L
          ((reductiveLieInvariantsEquiv K L).symm (a ⊗ₜ[K] q) : _root_.SymmetricAlgebra K L) ∈
      UniversalEnvelopingAlgebra.pbwFiltrationPrevious K L (i + j) := by
  rw [coe_reductiveHarishChandraChevalleyIso_symm_reductiveLieInvariantsEquiv_symm_tmul,
    _root_.SymmetricAlgebra.reductiveLieInvariantsEquiv_symm_tmul]
  set E := UniversalEnvelopingAlgebra.symmetricAlgebraEquiv K (center K L) a
  set c := ((harishChandraChevalleyIso b).symm q : U (derivedSeries K L 1))
  set s := UniversalEnvelopingAlgebra.pbwSymmetrizationMap K (derivedSeries K L 1)
    (q : _root_.SymmetricAlgebra K (derivedSeries K L 1))
  -- symmetrization is multiplicative up to lower degree and natural
  have hmul := UniversalEnvelopingAlgebra.pbwSymmetrizationMap_mul_sub_mem_pbwFiltrationPrevious
    K L (TauCeti.SymmetricAlgebra.map_mem_wordFiltration (center K L).incl.toLinearMap ha)
    (TauCeti.SymmetricAlgebra.map_mem_wordFiltration (derivedSeries K L 1).incl.toLinearMap hq)
  rw [← UniversalEnvelopingAlgebra.map_pbwSymmetrizationMap,
    ← UniversalEnvelopingAlgebra.map_pbwSymmetrizationMap,
    UniversalEnvelopingAlgebra.pbwSymmetrizationMap_apply_of_isLieAbelian K (center K L) a] at hmul
  -- the semisimple inverse is symmetrization up to lower degree
  have hc : UniversalEnvelopingAlgebra.map K (derivedSeries K L 1).incl (c - s) ∈
      UniversalEnvelopingAlgebra.pbwFiltrationPrevious K L j :=
    UniversalEnvelopingAlgebra.map_mem_pbwFiltrationPrevious K _
      (harishChandraChevalleyIso_symm_sub_pbwSymmetrizationMap_mem_pbwFiltrationPrevious b q hq)
  have hE : UniversalEnvelopingAlgebra.map K (center K L).incl E ∈
      UniversalEnvelopingAlgebra.pbwFiltration K L i :=
    UniversalEnvelopingAlgebra.map_mem_pbwFiltration K _
      ((UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_mem_pbwFiltration_iff K _).2 ha)
  have := sub_mem (UniversalEnvelopingAlgebra.mul_mem_pbwFiltrationPrevious_right K L hE hc) hmul
  rw [map_sub, mul_sub] at this
  convert this using 1
  abel

/-- **The inverse isomorphism `S(L)^L ≃ Z(U(L))` is symmetrization up to lower degree**: for an
invariant polynomial `p` of degree at most `n`, the central element attached to `p` and the
symmetrization of `p` differ in PBW degree strictly less than `n`. -/
theorem reductiveHarishChandraChevalleyIso_symm_sub_pbwSymmetrizationMap_mem_pbwFiltrationPrevious
    {n : ℕ} (p : lieInvariants K L L)
    (hp : (p : _root_.SymmetricAlgebra K L) ∈ wordFiltration (_root_.SymmetricAlgebra.ι K L) n) :
    (((reductiveHarishChandraChevalleyIso b).symm p : Subalgebra.center K (U L)) : U L) -
        UniversalEnvelopingAlgebra.pbwSymmetrizationMap K L p ∈
      UniversalEnvelopingAlgebra.pbwFiltrationPrevious K L n := by
  let J := (reductiveLieInvariantsEquiv K L).symm
  -- the difference, as a linear map on `S(z(L)) ⊗ S([L, L])^{[L, L]}`
  let D : SZ ⊗[K] lieInvariants K (derivedSeries K L 1) (derivedSeries K L 1) →ₗ[K] U L :=
    (Subalgebra.center K (U L)).val.toLinearMap ∘ₗ
        ((reductiveHarishChandraChevalleyIso b).symm.toAlgHom.toLinearMap ∘ₗ
          J.toAlgHom.toLinearMap) -
      UniversalEnvelopingAlgebra.pbwSymmetrizationMap K L ∘ₗ
        ((lieInvariants K L L).val.toLinearMap ∘ₗ J.toAlgHom.toLinearMap)
  have hD : D (reductiveLieInvariantsEquiv K L p) =
      (((reductiveHarishChandraChevalleyIso b).symm p : Subalgebra.center K (U L)) : U L) -
        UniversalEnvelopingAlgebra.pbwSymmetrizationMap K L p := by
    simp only [D, J, LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, Subalgebra.coe_val]
  rw [← hD]
  refine (Submodule.mem_comap (f := D)).mp (tensorFiltration_le_iff.mpr ?_
    (reductiveLieInvariantsEquiv_mem_tensorFiltration_iff.mpr hp))
  intro i j hij a ha q hq
  rw [Submodule.mem_comap] at hq ⊢
  simp only [D, J, LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgEquiv.coe_toAlgHom, Subalgebra.coe_val]
  exact UniversalEnvelopingAlgebra.pbwFiltrationPrevious_mono K L hij
    (reductiveHarishChandraChevalleyIso_symm_tmul_sub_mem b ha hq)

/-- **The leading term of the isomorphism `Z(U(L)) ≃ S(L)^L` is the symbol**: if the central
element `z` is the PBW symmetrization of `p`, homogeneous of degree `n` (such a `p` is a Lie
invariant, by `TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization_mem_center_iff`),
then the invariant attached to `z` agrees with `p` up to degree strictly less than `n`. This is the
reductive counterpart of `TauCeti.harishChandraChevalleyIso_sub_mem_wordFiltrationPrevious`. -/
theorem reductiveHarishChandraChevalleyIso_sub_mem_wordFiltrationPrevious {n : ℕ}
    (hn : IsUnit (n.factorial : K)) (p : homogeneousSubmodule K L n)
    {z : Subalgebra.center K (U L)}
    (hz : (z : U L) = UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization K L n hn p) :
    (reductiveHarishChandraChevalleyIso b z : _root_.SymmetricAlgebra K L) - p ∈
      wordFiltrationPrevious (_root_.SymmetricAlgebra.ι K L) n := by
  have hp : (p : _root_.SymmetricAlgebra K L) ∈ lieInvariants K L L := by
    rw [← UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization_mem_center_iff K L n hn, ← hz]
    exact z.property
  let P : lieInvariants K L L := ⟨p, hp⟩
  have h :=
    reductiveHarishChandraChevalleyIso_symm_sub_pbwSymmetrizationMap_mem_pbwFiltrationPrevious b P
      (range_pow_le_wordFiltration _ n p.property)
  rw [UniversalEnvelopingAlgebra.pbwSymmetrizationMap_of_mem K L p.property, ← hz] at h
  -- `Φ (z - Φ⁻¹ P) = Φ z - P`, and `z - Φ⁻¹ P` has PBW degree below `n`
  have hw := (reductiveHarishChandraChevalleyIso_mem_wordFiltrationPrevious_iff b
    (z := z - (reductiveHarishChandraChevalleyIso b).symm P)).2 (by
      rw [Subalgebra.coe_sub, ← neg_sub]
      exact neg_mem h)
  rwa [map_sub, AlgEquiv.apply_symm_apply, Subalgebra.coe_sub] at hw

/-! ### The associated graded map -/

/-- **The isomorphism `Z(U(L)) ≃ S(L)^L` induces the symbol identification**: for a central
element `z` of PBW degree at most `n`, the invariant attached to `z` agrees up to degree below `n`
with the invariant attached to the class of `z` by `Z_n / Z_{n-1} ≃ S^n(L)^L`. -/
theorem
    reductiveHarishChandraChevalleyIso_sub_centerPBWGradedInvariantIso_mem_wordFiltrationPrevious
    {n : ℕ} (hn : IsUnit (n.factorial : K))
    (z : UniversalEnvelopingAlgebra.centerPBWFiltration K L n) :
    (reductiveHarishChandraChevalleyIso b z : _root_.SymmetricAlgebra K L) -
        UniversalEnvelopingAlgebra.centerPBWGradedInvariantIso K L n hn
          (Submodule.Quotient.mk z) ∈
      wordFiltrationPrevious (_root_.SymmetricAlgebra.ι K L) n :=
  UniversalEnvelopingAlgebra.sub_centerPBWGradedInvariantIso_mem_wordFiltrationPrevious
    (reductiveHarishChandraChevalleyIso b).toLinearMap
    (fun hz ↦ (reductiveHarishChandraChevalleyIso_mem_wordFiltrationPrevious_iff b).2 hz)
    (fun hn p _ hz ↦ reductiveHarishChandraChevalleyIso_sub_mem_wordFiltrationPrevious b hn p hz)
    hn z

/-- **The degree-`n` component of the invariant attached to `z` is the symbol of `z`**: for a
central element `z` of PBW degree at most `n`, the degree-`n` homogeneous component of the invariant
attached to `z` is the invariant attached to the class of `z` by `Z_n / Z_{n-1} ≃ S^n(L)^L`. -/
theorem coe_decompose_reductiveHarishChandraChevalleyIso_eq_centerPBWGradedInvariantIso {n : ℕ}
    (hn : IsUnit (n.factorial : K)) (z : UniversalEnvelopingAlgebra.centerPBWFiltration K L n) :
    (DirectSum.decompose (homogeneousSubmodule K L)
        (reductiveHarishChandraChevalleyIso b z : _root_.SymmetricAlgebra K L) n :
          _root_.SymmetricAlgebra K L) =
      UniversalEnvelopingAlgebra.centerPBWGradedInvariantIso K L n hn (Submodule.Quotient.mk z) :=
  UniversalEnvelopingAlgebra.coe_decompose_eq_centerPBWGradedInvariantIso
    (reductiveHarishChandraChevalleyIso b).toLinearMap
    (fun hz ↦ (reductiveHarishChandraChevalleyIso_mem_wordFiltrationPrevious_iff b).2 hz)
    (fun hn p _ hz ↦ reductiveHarishChandraChevalleyIso_sub_mem_wordFiltrationPrevious b hn p hz)
    hn z

/-- **The isomorphism `Z(U(L)) ≃ S(L)^L` induces the canonical isomorphism
`gr Z(U(L)) ≃ₐ S(L)^L`**: for a central element `z` of PBW degree at most `n`, the degree-`n`
homogeneous component of the invariant attached to `z` is the image of the symbol of `z` under
`TauCeti.UniversalEnvelopingAlgebra.centerPBWAssociatedGradedInvariantIso`. -/
theorem coe_decompose_reductiveHarishChandraChevalleyIso_eq_centerPBWAssociatedGradedInvariantIso
    {n : ℕ} (z : UniversalEnvelopingAlgebra.centerPBWFiltration K L n) :
    (DirectSum.decompose (homogeneousSubmodule K L)
        (reductiveHarishChandraChevalleyIso b z : _root_.SymmetricAlgebra K L) n :
          _root_.SymmetricAlgebra K L) =
      UniversalEnvelopingAlgebra.centerPBWAssociatedGradedInvariantIso L
        (fun n ↦ IsUnit.natCast_factorial_of_algebra ℚ n)
        ⟨UniversalEnvelopingAlgebra.centerPBWSymbol K L n (Submodule.Quotient.mk z),
          UniversalEnvelopingAlgebra.centerPBWSymbol_mem K L n (Submodule.Quotient.mk z)⟩ :=
  UniversalEnvelopingAlgebra.coe_decompose_eq_centerPBWAssociatedGradedInvariantIso
    (reductiveHarishChandraChevalleyIso b).toLinearMap
    (fun hz ↦ (reductiveHarishChandraChevalleyIso_mem_wordFiltrationPrevious_iff b).2 hz)
    (fun hn p _ hz ↦ reductiveHarishChandraChevalleyIso_sub_mem_wordFiltrationPrevious b hn p hz)
    _ z

end TauCeti
