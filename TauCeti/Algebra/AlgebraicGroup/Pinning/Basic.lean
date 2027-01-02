/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative
import TauCeti.LinearAlgebra.RootSystem.Positive

/-!
# Pinnings with a chosen split maximal torus over a connected base

A pinning consists of a split maximal torus, a Borel containing it, and a generator of
its Lie algebra's root space for each simple root. The positive roots are the nontrivial
adjoint weights whose entire root space lies in the Lie algebra of the Borel. The simple
roots are the positive roots which cannot be written as the sum of two positive roots.
Thus the indexing of the generators is determined by the group, torus, and Borel; it is
not an independently supplied root system. The base spectrum is required to be connected:
on a disconnected base different components can select opposite positive systems, so global
characters alone need not index all fiberwise simple roots.

`Pinning` records generators as linear equivalences from the base ring onto the simple
root spaces. This expresses generation and freeness, rather than merely choosing nonzero
vectors, which would be insufficient over a ring. Smoothness and finite type remain
explicit hypotheses; reductivity over the base is certified by the data. A pinning is determined
by its torus, its Borel subgroup and its root vectors (`TauCeti.Pinning.ext_rootVector`).

## References

* B. Conrad, *Reductive Group Schemes* (2014), §5.1.
* J. S. Milne, *Algebraic Groups* (2017), §21.1 (positive and simple roots).
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] {r : ℕ}

namespace SplitMaximalTorus

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- A positive root relative to a closed subgroup is a nontrivial adjoint weight whose
root space lies in the subgroup's tangent Lie algebra. For a Borel containing the torus
in a reductive group over a connected base, this is its positive root system. Characters
are written additively in the exponent lattice of the torus. -/
def IsPositiveRoot (T : SplitMaximalTorus R H r) (B : HopfIdeal R H)
    (α : ULift.{u} (Fin r) →₀ ℤ) : Prop :=
  Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom ∧
    ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α),
      Derivation.cotangentLinearEquiv (B := R) x ∈ B.lieSubalgebra

/-- The adjoint-weight and tangent-containment characterization of positivity. -/
theorem isPositiveRoot_iff (T : SplitMaximalTorus R H r) (B : HopfIdeal R H)
    (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.IsPositiveRoot B α ↔
      Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom ∧
        ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α),
          Derivation.cotangentLinearEquiv (B := R) x ∈ B.lieSubalgebra := Iff.rfl

/-- A positive root is nonzero. -/
theorem IsPositiveRoot.ne_zero {T : SplitMaximalTorus R H r} {B : HopfIdeal R H}
    {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsPositiveRoot B α) : α ≠ 0 := fun h ↦
  (Derivation.mem_nontrivialAdjointWeights.mp ((T.isPositiveRoot_iff B α).mp hα).1).1
    (ofAdd_eq_one.mpr h)

/-- The root space of a positive root contains a nonzero vector. -/
theorem IsPositiveRoot.exists_mem_ne_zero {T : SplitMaximalTorus R H r} {B : HopfIdeal R H}
    {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsPositiveRoot B α) :
    ∃ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α), x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot
    (Derivation.mem_nontrivialAdjointWeights.mp ((T.isPositiveRoot_iff B α).mp hα).1).2

/-- A simple root is a positive root which is not the sum of two positive roots. -/
def IsSimpleRoot (T : SplitMaximalTorus R H r) (B : HopfIdeal R H)
    (α : ULift.{u} (Fin r) →₀ ℤ) : Prop :=
  T.IsPositiveRoot B α ∧ ∀ β γ, T.IsPositiveRoot B β → T.IsPositiveRoot B γ → α ≠ β + γ

/-- The indecomposable-positive-root characterization of simplicity. -/
theorem isSimpleRoot_iff (T : SplitMaximalTorus R H r) (B : HopfIdeal R H)
    (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.IsSimpleRoot B α ↔ T.IsPositiveRoot B α ∧
      ∀ β γ, T.IsPositiveRoot B β → T.IsPositiveRoot B γ → α ≠ β + γ := Iff.rfl

/-- **The simple roots are the members of a base.** Let `e` be an injective homomorphism from the
weight lattice of a root datum `P` to the characters of `T`. If the positive roots of `T` relative
to `B` are roots of `P`, and are the positive roots of a base `b`, then a root of `P` is simple
relative to `B` exactly when it belongs to `b`. -/
theorem isSimpleRoot_iff_mem_support {ι X Y F : Type*} [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base} (T : SplitMaximalTorus R H r)
    (B : HopfIdeal R H) [FunLike F X (ULift.{u} (Fin r) →₀ ℤ)]
    [AddMonoidHomClass F X (ULift.{u} (Fin r) →₀ ℤ)] {e : F} (he : Function.Injective e)
    (hroot : ∀ α, T.IsPositiveRoot B α → ∃ i, e (P.root i) = α)
    (hB : ∀ i, T.IsPositiveRoot B (e (P.root i)) ↔ b.IsPos i) (i : ι) :
    T.IsSimpleRoot B (e (P.root i)) ↔ i ∈ b.support := by
  rw [T.isSimpleRoot_iff, mem_support_iff_isPos_and_forall_ne_add, hB]
  refine and_congr_right fun _ ↦ ⟨fun h j k hj hk hijk ↦
    h _ _ ((hB j).mpr hj) ((hB k).mpr hk) (by rw [hijk, map_add]), fun h β γ hβ hγ hs ↦ ?_⟩
  obtain ⟨j, rfl⟩ := hroot β hβ
  obtain ⟨k, rfl⟩ := hroot γ hγ
  exact h j k ((hB j).mp hβ) ((hB k).mp hγ) (he (by rw [hs, map_add]))

/-- A simple root is positive. -/
theorem IsSimpleRoot.isPositiveRoot {T : SplitMaximalTorus R H r} {B : HopfIdeal R H}
    {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsSimpleRoot B α) : T.IsPositiveRoot B α :=
  ((T.isSimpleRoot_iff B α).mp hα).1

/-- A commutative group, for example a torus, has no positive roots. -/
@[simp]
theorem not_isPositiveRoot_of_isCocomm [Coalgebra.IsCocomm R H] (T : SplitMaximalTorus R H r)
    (B : HopfIdeal R H) (α : ULift.{u} (Fin r) →₀ ℤ) : ¬ T.IsPositiveRoot B α := fun h ↦ by
  simpa using ((T.isPositiveRoot_iff B α).mp h).1

/-- A commutative group, for example a torus, has no simple roots. -/
@[simp]
theorem not_isSimpleRoot_of_isCocomm [Coalgebra.IsCocomm R H] (T : SplitMaximalTorus R H r)
    (B : HopfIdeal R H) (α : ULift.{u} (Fin r) →₀ ℤ) : ¬ T.IsSimpleRoot B α := fun h ↦
  T.not_isPositiveRoot_of_isCocomm B α h.isPositiveRoot

end SplitMaximalTorus

/-- A pinning over a connected base of a smooth finite-type reductive affine group with a split
maximal torus: a Borel containing the torus and trivializations of all simple root spaces.
Only the intrinsically determined simple roots index the trivializations. -/
@[ext]
structure Pinning (R : Type u) [CommRing R] (H : CommHopfAlgCat.{u} R)
    [Algebra.FiniteType R H] [Algebra.Smooth R H]
    [ConnectedSpace (PrimeSpectrum R)] (r : ℕ) where
  /-- Reductivity over the base, including all geometric fibers. -/
  reductive : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H)
  /-- The chosen parametrized split maximal torus. -/
  torus : SplitMaximalTorus R H r
  /-- The ideal cutting out the chosen Borel subgroup. -/
  borel : HopfIdeal R H
  /-- The subgroup is a Borel over the base. -/
  isBorel : borel.IsBorelOver R H
  /-- The torus lies in the Borel; inclusions of defining ideals reverse subgroup inclusions. -/
  borel_le_torus : borel ≤ torus.definingIdeal
  /-- A generator, including its rank-one freeness certificate, for every simple root space. -/
  rootSpaceEquiv : ∀ α : {α // torus.IsSimpleRoot borel α},
    R ≃ₗ[R] Derivation.adjointWeightSpace torus.coordinateMap.hom (Multiplicative.ofAdd α.val)

namespace Pinning

variable [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum R)]

/-- A pinned group over a field is connected, because it is reductive. -/
theorem connectedSpace {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    [Algebra.Smooth k H] (P : Pinning k H r) : ConnectedSpace (PrimeSpectrum H) :=
  P.reductive.reductiveCommHopfAlgProperty.geometricallyConnected.connectedSpace

/-- The chosen root vector is the image of `1` in the trivialized simple root space. -/
noncomputable def rootVector (P : Pinning R H r)
    (α : {α // P.torus.IsSimpleRoot P.borel α}) :
    Module.Dual R (Bialgebra.CotangentSpace R H) :=
  (P.rootSpaceEquiv α 1).val

/-- A pinning's root vector is the image of the unit under its root-space equivalence. -/
@[simp]
theorem rootVector_def (P : Pinning R H r)
    (α : {α // P.torus.IsSimpleRoot P.borel α}) :
    P.rootVector α = (P.rootSpaceEquiv α 1).val := (rfl)

/-- A chosen root vector belongs to the weight space of its simple root. -/
@[simp↓]
theorem rootVector_mem (P : Pinning R H r)
    (α : {α // P.torus.IsSimpleRoot P.borel α}) :
    P.rootVector α ∈
      Derivation.adjointWeightSpace P.torus.coordinateMap.hom (Multiplicative.ofAdd α.val) :=
  (P.rootSpaceEquiv α 1).property

/-- The trivialization of a simple root space sends a scalar `c` to the multiple `c • X_α` of the
chosen root vector. -/
theorem coe_rootSpaceEquiv_apply (P : Pinning R H r)
    (α : {α // P.torus.IsSimpleRoot P.borel α}) (c : R) :
    (P.rootSpaceEquiv α c : Module.Dual R (Bialgebra.CotangentSpace R H)) =
      c • P.rootVector α := by
  rw [rootVector_def, ← Submodule.coe_smul, ← map_smul, smul_eq_mul, mul_one]

/-- A chosen root vector is a free generator of its root space: distinct scalars give distinct
multiples of it. -/
theorem smul_rootVector_injective (P : Pinning R H r)
    (α : {α // P.torus.IsSimpleRoot P.borel α}) :
    Function.Injective fun c : R ↦ c • P.rootVector α := fun a b h ↦
  (P.rootSpaceEquiv α).injective <| Subtype.ext <| by
    rw [coe_rootSpaceEquiv_apply, coe_rootSpaceEquiv_apply]
    exact h

/-- The chosen root vectors are nonzero, because a connected spectrum is nonempty, so the base ring
is nontrivial. -/
@[simp↓]
theorem rootVector_ne_zero (P : Pinning R H r)
    (α : {α // P.torus.IsSimpleRoot P.borel α}) : P.rootVector α ≠ 0 := fun h ↦ by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  exact one_ne_zero (α := R) (P.smul_rootVector_injective α (by simp only [h, smul_zero]))

/-- Equal pinnings have the same root vector at every simple root. The index types of the two
families of root vectors depend on the pinnings, so the root vectors are compared at a character
which is a simple root for both. -/
theorem rootVector_congr {P Q : Pinning R H r} (h : P = Q) (α : ULift.{u} (Fin r) →₀ ℤ)
    (hP : P.torus.IsSimpleRoot P.borel α) (hQ : Q.torus.IsSimpleRoot Q.borel α) :
    P.rootVector ⟨α, hP⟩ = Q.rootVector ⟨α, hQ⟩ := by
  subst h
  rfl

/-- **Pinnings are determined by their torus, Borel subgroup and root vectors.** The simple roots
indexing the root vectors are read off from the torus and the Borel subgroup, so they agree once
these do. -/
theorem ext_rootVector {P Q : Pinning R H r} (htorus : P.torus = Q.torus)
    (hborel : P.borel = Q.borel)
    (hroot : ∀ α (hP : P.torus.IsSimpleRoot P.borel α) (hQ : Q.torus.IsSimpleRoot Q.borel α),
      P.rootVector ⟨α, hP⟩ = Q.rootVector ⟨α, hQ⟩) :
    P = Q := by
  obtain ⟨_, T, B, _, _, e⟩ := P
  obtain ⟨_, T', B', _, _, e'⟩ := Q
  dsimp only at htorus hborel hroot
  subst htorus hborel
  congr
  funext α
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_ring
  have h := hroot α.val α.property α.property
  rw [rootVector_def, rootVector_def] at h
  exact Subtype.ext h

end Pinning

end TauCeti
