/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.ChevalleyRestriction
public import TauCeti.Algebra.Lie.Reductive.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.InvariantsProd

/-!
# Chevalley's restriction theorem for a reductive Lie algebra

Let `L` be a finite-dimensional reductive Lie algebra over a field `K` of characteristic zero.
Through the central/derived splitting `TauCeti.centerDerivedEquiv : L ≃ z(L) × [L, L]`, the
transport of invariants along it (`TauCeti.SymmetricAlgebra.lieInvariantsCongr`) and the
invariants of a product with an abelian factor
(`TauCeti.SymmetricAlgebra.lieInvariantsProdEquiv`), the adjoint invariants are

`S(L)^L ≃ₐ S(z(L)) ⊗ S([L, L])^{[L, L]}` (`TauCeti.SymmetricAlgebra.reductiveLieInvariantsEquiv`).

For `K` algebraically closed and a Cartan subalgebra `H` of `[L, L]`, tensoring the identity of
`S(z(L))` with Chevalley's restriction isomorphism of the derived ideal
(`LieSubalgebra.lieChevalleyRestrictionIso`) gives **Chevalley's restriction isomorphism of `L`**,

`S(L)^L ≃ₐ S(z(L)) ⊗ S(H)^W` (`LieSubalgebra.reductiveLieChevalleyRestrictionIso`).

The restriction square `LieSubalgebra.map_val_reductiveLieChevalleyRestrictionIso_apply` says that
`LieSubalgebra.reductiveLieChevalleyRestrictionIso H`, followed by the inclusion of `S(H)^W`, is the
algebra map `TauCeti.reductiveCartanRestriction H`:
`S(L) ≃ S(z(L)) ⊗ S([L, L]) → S(z(L)) ⊗ S(H)`, `id ⊗` the map `TauCeti.lieCartanRestriction H`
induced by the Killing-orthogonal projection `[L, L] → H`. It is restriction of polynomial
functions from `L` to `z(L) × H` through identifications of symmetric algebras with polynomial
functions: the Killing identifications for `[L, L]` and `H`, as for `TauCeti.lieCartanRestriction`,
and any nondegenerate bilinear form on `z(L)`.

## Main definitions

* `TauCeti.SymmetricAlgebra.reductiveLieInvariantsEquiv`:
  `S(L)^L ≃ₐ S(z(L)) ⊗ S([L, L])^{[L, L]}`.
* `TauCeti.reductiveCartanRestriction`: the algebra map `S(L) → S(z(L)) ⊗ S(H)`,
  `id ⊗ TauCeti.lieCartanRestriction H` after the splitting.
* `LieSubalgebra.reductiveLieChevalleyRestrictionIso`: `S(L)^L ≃ₐ S(z(L)) ⊗ S(H)^W`.

## Main results

* `SymmetricAlgebra.reductiveLieInvariantsEquiv_symm_tmul`: the inverse on `a ⊗ q` is the
  product of the images of `a ∈ S(z(L))` and `q ∈ S([L, L])^{[L, L]}` in `S(L)`.
* `TauCeti.reductiveCartanRestriction_ι`: the restriction on a generator.
* `LieSubalgebra.reductiveLieChevalleyRestrictionIso_apply`: the isomorphism is
  `id ⊗ lieChevalleyRestrictionIso` after `reductiveLieInvariantsEquiv`.
* `LieSubalgebra.map_val_reductiveLieChevalleyRestrictionIso_apply`: the restriction square.
* `LieSubalgebra.reductiveCartanRestriction_reductiveLieChevalleyRestrictionIso_symm_apply`: the
  restriction of the invariant corresponding to `y` is `y`.
* `LieSubalgebra.reductiveLieChevalleyRestrictionIso_symm_tmul`: the inverse on `a ⊗ q` is the
  product of `a` and the invariant of the derived ideal restricting to `q`.

## References

* J. Dixmier, *Enveloping Algebras*, AMS GSM 11 (1996), §1.6, for reductive Lie algebras, and
  §7.3, for Chevalley's restriction theorem.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §23.1, for
  Chevalley's restriction theorem in the semisimple case.
-/

public section

open scoped TensorProduct

namespace TauCeti.SymmetricAlgebra

open _root_.SymmetricAlgebra

section Reductive

variable (K L : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.HasCentralRadical K L]

open _root_.LieAlgebra

/-- **The adjoint invariants of a reductive Lie algebra**,
`S(L)^L ≃ₐ S(z(L)) ⊗ S([L, L])^{[L, L]}`: transport along the central/derived splitting
`L ≃ z(L) × [L, L]` followed by the invariants of a product with an abelian factor. -/
noncomputable def reductiveLieInvariantsEquiv :
    lieInvariants K L L ≃ₐ[K]
      SymmetricAlgebra K (center K L) ⊗[K] lieInvariants K (derivedSeries K L 1)
        (derivedSeries K L 1) :=
  (lieInvariantsCongr K (TauCeti.centerDerivedEquiv K L)).trans
    (lieInvariantsProdEquiv K (center K L) (derivedSeries K L 1))

variable {K L}

/-- The inverse of `reductiveLieInvariantsEquiv` on `a ⊗ q` is the product of the images of
`a ∈ S(z(L))` and `q ∈ S([L, L])^{[L, L]}` in `S(L)`, along the inclusions. -/
@[simp]
theorem _root_.SymmetricAlgebra.reductiveLieInvariantsEquiv_symm_tmul
    (a : SymmetricAlgebra K (center K L))
    (q : lieInvariants K (derivedSeries K L 1) (derivedSeries K L 1)) :
    ((reductiveLieInvariantsEquiv K L).symm (a ⊗ₜ[K] q) : SymmetricAlgebra K L) =
      map K (center K L).incl.toLinearMap a *
        map K (derivedSeries K L 1).incl.toLinearMap (q : SymmetricAlgebra K _) := by
  simp only [reductiveLieInvariantsEquiv, AlgEquiv.symm_trans_apply,
    coe_lieInvariantsCongr_symm_apply, coe_lieInvariantsProdEquiv_symm_apply,
    lieInvariantsProdHom_tmul, map_mul, ← AlgHom.comp_apply, map_comp_map]
  -- on generators, `centerDerivedEquiv⁻¹ ∘ inl` and `∘ inr` are the inclusions; `incl` is kept
  -- pointwise so that `LieIdeal.incl_apply` closes both goals
  congr 2 <;> ext x <;> simp [-LieIdeal.incl_coe]

/-- `reductiveLieInvariantsEquiv`, followed by the inclusion of `S([L, L])^{[L, L]}`, is
`S(L) ≃ S(z(L) × [L, L]) ≃ S(z(L)) ⊗ S([L, L])`. -/
@[simp]
theorem map_val_reductiveLieInvariantsEquiv_apply (p : lieInvariants K L L) :
    Algebra.TensorProduct.map (AlgHom.id K _)
        (lieInvariants K (derivedSeries K L 1) (derivedSeries K L 1)).val
        (reductiveLieInvariantsEquiv K L p) =
      prodEquiv K (center K L) (derivedSeries K L 1)
        (map K (TauCeti.centerDerivedEquiv K L).toLinearMap p) := by
  rw [← coe_lieInvariantsCongr_apply, ← lieInvariantsProdHom_lieInvariantsProdEquiv,
    prodEquiv_lieInvariantsProdHom, reductiveLieInvariantsEquiv, AlgEquiv.trans_apply]

end Reductive

end TauCeti.SymmetricAlgebra

namespace TauCeti

open _root_.LieAlgebra TauCeti.SymmetricAlgebra

variable {K : Type*} [Field K] [CharZero K]
  {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasCentralRadical K L]
  (H : LieSubalgebra K (derivedSeries K L 1)) [H.IsCartanSubalgebra]

/-- The algebra map `S(L) → S(z(L)) ⊗ S(H)`: the splitting `S(L) ≃ S(z(L)) ⊗ S([L, L])` induced by
`L ≃ z(L) × [L, L]`, followed by `id ⊗ TauCeti.lieCartanRestriction H`, the map
`S([L, L]) → S(H)` induced by the Killing-orthogonal projection `[L, L] → H`. Through the Killing
identifications for `[L, L]` and `H` and any nondegenerate bilinear form on `z(L)`, it is
restriction of polynomial functions from `L` to `z(L) × H`. -/
noncomputable def reductiveCartanRestriction :
    _root_.SymmetricAlgebra K L →ₐ[K] _root_.SymmetricAlgebra K (center K L) ⊗[K]
      _root_.SymmetricAlgebra K H :=
  (Algebra.TensorProduct.map (AlgHom.id K _) (lieCartanRestriction H)).comp
    ((_root_.SymmetricAlgebra.prodEquiv K (center K L) (derivedSeries K L 1)).toAlgHom.comp
      (_root_.SymmetricAlgebra.map K (centerDerivedEquiv K L).toLinearMap))

/-- `reductiveCartanRestriction H` is `id ⊗ lieCartanRestriction H` after
`S(L) ≃ S(z(L)) ⊗ S([L, L])`. -/
theorem reductiveCartanRestriction_apply (p : _root_.SymmetricAlgebra K L) :
    reductiveCartanRestriction H p =
      Algebra.TensorProduct.map (AlgHom.id K _) (lieCartanRestriction H)
        (_root_.SymmetricAlgebra.prodEquiv K (center K L) (derivedSeries K L 1)
          (_root_.SymmetricAlgebra.map K (centerDerivedEquiv K L).toLinearMap p)) :=
  (rfl)

/-- `reductiveCartanRestriction H` sends the generator `x` to `z ⊗ 1 + 1 ⊗ π d`, where `(z, d)` is
the central/derived splitting of `x` and `π : [L, L] → H` is the Killing-orthogonal projection. -/
@[simp]
theorem reductiveCartanRestriction_ι (x : L) :
    reductiveCartanRestriction H (_root_.SymmetricAlgebra.ι K L x) =
      _root_.SymmetricAlgebra.ι K (center K L) (centerDerivedEquiv K L x).1 ⊗ₜ 1 +
        1 ⊗ₜ _root_.SymmetricAlgebra.ι K H
          (killingCartanProjection H (centerDerivedEquiv K L x).2) := by
  simp [reductiveCartanRestriction_apply]

end TauCeti

namespace LieSubalgebra

open LieAlgebra TauCeti TauCeti.SymmetricAlgebra

variable {K : Type*} [Field K] [CharZero K]
  {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasCentralRadical K L]
  (H : LieSubalgebra K (derivedSeries K L 1)) [H.IsCartanSubalgebra] [IsAlgClosed K]

/-- **Chevalley's restriction isomorphism of a reductive Lie algebra**,
`S(L)^L ≃ₐ S(z(L)) ⊗ S(H)^W`: `reductiveLieInvariantsEquiv` followed by the identity of `S(z(L))`
tensored with Chevalley's restriction isomorphism `S([L, L])^{[L, L]} ≃ S(H)^W` of the derived
ideal. -/
noncomputable def reductiveLieChevalleyRestrictionIso :
    lieInvariants K L L ≃ₐ[K] _root_.SymmetricAlgebra K (center K L) ⊗[K] linearInvariants H :=
  (reductiveLieInvariantsEquiv K L).trans
    (Algebra.TensorProduct.congr AlgEquiv.refl H.lieChevalleyRestrictionIso)

/-- Chevalley's restriction isomorphism of `L` is the identity of `S(z(L))` tensored with
Chevalley's restriction isomorphism of the derived ideal, after `reductiveLieInvariantsEquiv`. -/
theorem reductiveLieChevalleyRestrictionIso_apply (p : lieInvariants K L L) :
    H.reductiveLieChevalleyRestrictionIso p =
      Algebra.TensorProduct.congr
        (AlgEquiv.refl : _root_.SymmetricAlgebra K (center K L) ≃ₐ[K] _)
        H.lieChevalleyRestrictionIso (reductiveLieInvariantsEquiv K L p) :=
  (rfl)

/-- **The restriction square**: Chevalley's restriction isomorphism of `L`, followed by the
inclusion of `S(H)^W`, is `TauCeti.reductiveCartanRestriction H`. -/
@[simp]
theorem map_val_reductiveLieChevalleyRestrictionIso_apply (p : lieInvariants K L L) :
    Algebra.TensorProduct.map (AlgHom.id K _) (linearInvariants H).val
        (H.reductiveLieChevalleyRestrictionIso p) =
      reductiveCartanRestriction H p := by
  rw [reductiveCartanRestriction_apply, ← map_val_reductiveLieInvariantsEquiv_apply,
    reductiveLieChevalleyRestrictionIso, AlgEquiv.trans_apply]
  generalize reductiveLieInvariantsEquiv K L p = y
  induction y using TensorProduct.inductionOn with
  | tmul a q => simp
  | add y y' hy hy' => simp only [map_add, hy, hy']

/-- **The restriction square, inverted**: restricting the invariant of `L` corresponding to
`y ∈ S(z(L)) ⊗ S(H)^W` along `TauCeti.reductiveCartanRestriction H` gives back `y`, included in
`S(z(L)) ⊗ S(H)`. -/
@[simp]
theorem reductiveCartanRestriction_reductiveLieChevalleyRestrictionIso_symm_apply
    (y : _root_.SymmetricAlgebra K (center K L) ⊗[K] linearInvariants H) :
    reductiveCartanRestriction H
        (H.reductiveLieChevalleyRestrictionIso.symm y : _root_.SymmetricAlgebra K L) =
      Algebra.TensorProduct.map (AlgHom.id K _) (linearInvariants H).val y := by
  rw [← map_val_reductiveLieChevalleyRestrictionIso_apply, AlgEquiv.apply_symm_apply]

/-- The inverse of Chevalley's restriction isomorphism of `L` on `a ⊗ q` is the product of the
image of `a ∈ S(z(L))` and of the invariant of `[L, L]` restricting to `q`, in `S(L)`. -/
@[simp]
theorem reductiveLieChevalleyRestrictionIso_symm_tmul
    (a : _root_.SymmetricAlgebra K (center K L)) (q : linearInvariants H) :
    (H.reductiveLieChevalleyRestrictionIso.symm (a ⊗ₜ[K] q) : _root_.SymmetricAlgebra K L) =
      _root_.SymmetricAlgebra.map K (center K L).incl.toLinearMap a *
        _root_.SymmetricAlgebra.map K (derivedSeries K L 1).incl.toLinearMap
          (H.lieChevalleyRestrictionIso.symm q :
            _root_.SymmetricAlgebra K (derivedSeries K L 1)) := by
  simp [reductiveLieChevalleyRestrictionIso]

end LieSubalgebra
