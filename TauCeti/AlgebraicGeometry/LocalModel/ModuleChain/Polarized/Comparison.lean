/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.Adjoint

/-!
# Comparing two polarizations of a periodic system

Let `ψ` and `ψ'` be two polarizations of the same periodic system `Λ ↦ M_Λ` of `R`-modules, with
values in the same module `L`. Both pairings are perfect, so there is exactly one automorphism `u`
of the system with `ψ(u m, n) = ψ'(m, n)`. We call it the comparison of `ψ` with `ψ'`. It is its
own adjoint for `ψ`, because both pairings are antisymmetric.

An endomorphism `f` satisfies `ψ(f m, f n) = ψ'(m, n)` if and only if `f* f = u`. So the
isometries from `ψ'` to `ψ` are the solutions of this equation. If `s` is a square root of `u` with
`s* = s`, for example a square root that is a polynomial in `u`, then `s` is one of them.

## Main definitions

* `TauCeti.PELDatum.Polarization.comparison`: the automorphism `u` with `ψ(u m, n) = ψ'(m, n)`.

## Main results

* `TauCeti.PELDatum.Polarization.eq_comparison_iff`: the characterization of the comparison.
* `TauCeti.PELDatum.Polarization.adjoint_toHom_comparison`: the comparison is self-adjoint.
* `TauCeti.PELDatum.Polarization.adjoint_mul_self_eq_comparison_iff`: `f* f = u` if and only if
  `ψ(f m, f n) = ψ'(m, n)`.
* `TauCeti.PELDatum.Polarization.comparison_baseChange`: the comparison commutes with extension of
  scalars.

## References

* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Chapter 3 and its appendix.
-/

public section

noncomputable section

universe u w w' x

namespace TauCeti.PELDatum.Polarization

open ELDatum ELDatum.PeriodicSystem

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : PELDatum O K B V} {R : Type u} [CommRing R]
  [Algebra O R] {P : ELDatum.PeriodicSystem.{u, w} D.toELDatum R} {L : Type x} [AddCommGroup L]
  [Module R L] (ψ ψ' ψ'' : D.Polarization P L)

/-- The component at `Λ` of the comparison: `m ↦ ψ'(m, ·)`, read in `M_Λ` through the duality
isomorphism of `ψ`. -/
private def comparisonEquiv (Λ : D.Lattice) : (P.rep Λ).Equiv (P.rep Λ) :=
  .mk ((ψ'.duality Λ).trans (ψ.duality Λ).symm) fun a ↦ LinearMap.ext fun m ↦
    ψ.pairing_ext fun n ↦ by simp [ψ.pairing_action, ψ'.pairing_action]

private theorem pairing_comparisonEquiv (Λ : D.Lattice) (m : P.obj Λ) (n : P.obj (D.dual Λ)) :
    ψ.pairing Λ (ψ.comparisonEquiv ψ' Λ m) n = ψ'.pairing Λ m n := by
  rw [comparisonEquiv, Representation.Equiv.mk_apply]
  simp

/-- The **comparison** of two polarizations `ψ` and `ψ'` of a periodic system with values in the
same module: the automorphism `u` of the system with `ψ(u m, n) = ψ'(m, n)`. -/
def comparison : P.Iso P where
  equiv := ψ.comparisonEquiv ψ'
  equiv_map b Λ Λ' h m := ψ.pairing_ext fun n ↦ by
    rw [pairing_comparisonEquiv, ψ.pairing_map, ψ'.pairing_map, pairing_comparisonEquiv]

/-- The defining property of the comparison: `ψ(u m, n) = ψ'(m, n)`. -/
@[simp]
theorem pairing_comparison_equiv_left (Λ : D.Lattice) (m : P.obj Λ) (n : P.obj (D.dual Λ)) :
    ψ.pairing Λ ((ψ.comparison ψ').equiv Λ m) n = ψ'.pairing Λ m n :=
  ψ.pairing_comparisonEquiv ψ' Λ m n

variable {ψ ψ' ψ''} in
/-- The comparison is the only automorphism `e` with `ψ(e m, n) = ψ'(m, n)`. -/
theorem eq_comparison_iff {e : P.Iso P} : e = ψ.comparison ψ' ↔ ∀ (Λ : D.Lattice) (m : P.obj Λ)
    (n : P.obj (D.dual Λ)), ψ.pairing Λ (e.equiv Λ m) n = ψ'.pairing Λ m n := by
  refine ⟨fun h Λ m n ↦ by simp [h], fun h ↦ ?_⟩
  ext Λ m
  exact ψ.pairing_ext fun n ↦ by simp [h]

@[simp]
theorem comparison_self : ψ.comparison ψ = .refl P :=
  (eq_comparison_iff.2 fun Λ m n ↦ by simp).symm

@[simp]
theorem comparison_trans_comparison :
    (ψ'.comparison ψ'').trans (ψ.comparison ψ') = ψ.comparison ψ'' :=
  eq_comparison_iff.2 fun Λ m n ↦ by simp

@[simp]
theorem comparison_symm : (ψ.comparison ψ').symm = ψ'.comparison ψ :=
  eq_comparison_iff.2 fun Λ m n ↦ by
    rw [← pairing_comparison_equiv_left ψ ψ']
    simp

/-- The comparison can be moved to the second argument: `ψ(m, u n) = ψ'(m, n)`. -/
@[simp]
theorem pairing_comparison_equiv_right (Λ : D.Lattice) (m : P.obj Λ) (n : P.obj (D.dual Λ)) :
    ψ.pairing Λ m ((ψ.comparison ψ').equiv (D.dual Λ) n) = ψ'.pairing Λ m n := by
  rw [← neg_inj, ← ψ.pairing_dual_transition_eq_neg, ← ψ'.pairing_dual_transition_eq_neg]
  simp

/-- The comparison of two polarizations is self-adjoint. -/
@[simp]
theorem adjoint_toHom_comparison :
    ψ.adjoint (ψ.comparison ψ').toHom = (ψ.comparison ψ').toHom :=
  (ψ.eq_adjoint_iff.2 fun Λ m n ↦ by simp).symm

variable {ψ ψ'} in
/-- An endomorphism `f` satisfies `f* f = u`, where `u` is the comparison of `ψ` with `ψ'`, if and
only if `ψ(f m, f n) = ψ'(m, n)` for all `m` and `n`. -/
theorem adjoint_mul_self_eq_comparison_iff {f : P.Hom P} :
    ψ.adjoint f * f = (ψ.comparison ψ').toHom ↔ ∀ (Λ : D.Lattice) (m : P.obj Λ)
      (n : P.obj (D.dual Λ)), ψ.pairing Λ (f.hom Λ m) (f.hom (D.dual Λ) n) = ψ'.pairing Λ m n := by
  refine ⟨fun h Λ m n ↦ ?_, fun h ↦ ?_⟩
  · rw [← pairing_adjoint_hom_left, ← Hom.mul_hom_apply, h]
    simp
  · ext Λ m
    exact ψ.pairing_ext fun n ↦ by simp [h]

/-- The comparison does not change when the module of values is replaced by an isomorphic one. -/
@[simp]
theorem comparison_congrLine {L' : Type*} [AddCommGroup L'] [Module R L'] (e : L ≃ₗ[R] L') :
    (ψ.congrLine e).comparison (ψ'.congrLine e) = ψ.comparison ψ' :=
  (eq_comparison_iff.2 fun Λ m n ↦ by simp).symm

/-- The comparison of two polarizations transported along an isomorphism `e` of periodic systems is
the conjugate of their comparison by `e`. -/
@[simp]
theorem comparison_congr {Q : ELDatum.PeriodicSystem.{u, w'} D.toELDatum R} (e : P.Iso Q) :
    (ψ.congr e).comparison (ψ'.congr e) = (e.symm.trans (ψ.comparison ψ')).trans e :=
  (eq_comparison_iff.2 fun Λ m n ↦ by simp).symm

/-- The comparison of two extensions of scalars is the extension of scalars of the comparison. -/
@[simp]
theorem comparison_baseChange [∀ Λ, Module.Finite R (P.obj Λ)] [∀ Λ, Module.Projective R (P.obj Λ)]
    (S : Type*) [CommRing S] [Algebra O S] [Algebra R S] [IsScalarTower O R S] :
    (ψ.baseChange S).comparison (ψ'.baseChange S) = (ψ.comparison ψ').baseChange S := by
  refine (eq_comparison_iff.2 fun Λ m n ↦ ?_).symm
  -- The comparison is adjoint to the identity, for the pairings of `ψ` and of `ψ'`.
  have h := LinearMap.baseChange₂_baseChange_adjoint S (p := ψ.pairing Λ) (q := ψ'.pairing Λ)
    (f := ((ψ.comparison ψ').toHom.hom Λ).toLinearMap) (g := .id) (by simp) m n
  rw [← Representation.IntertwiningMap.coe_baseChange, LinearMap.baseChange_id] at h
  refine .trans ?_ h
  rw [← Hom.baseChange_hom, ← Iso.toHom_baseChange, Iso.toHom_hom]
  -- By definition the pairing of `ψ.baseChange S` is `(ψ.pairing Λ).baseChange₂ S`.
  rfl

end TauCeti.PELDatum.Polarization
