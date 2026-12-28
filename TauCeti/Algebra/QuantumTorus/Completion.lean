/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuantumTorus.Positive
public import TauCeti.RingTheory.FilteredAlgebra.AlgHom
public import TauCeti.Algebra.Lie.Filtered.BCH

import TauCeti.Algebra.Lie.InnerAutomorphism

/-!
# Completions and conjugation actions on based quantum tori

For positive degree data `(L, P, δ)`, lattice maps along `TauCeti.PositiveDegreeMap` and coefficient
ring maps extend continuously to the completions of the degree filtration
`TauCeti.QuantumTorus.positiveFiltration` (`TauCeti.QuantumTorus.mapCompletionLattice`,
`TauCeti.QuantumTorus.mapCompletionRingHom`). Over a commutative `ℚ`-algebra, the commutator action
of the strictly positive Lie algebra integrates via `TauCeti.AlgFiltration.completedBCHAction` to
an action of the completed BCH group on the completed positive subalgebra by `R`-algebra
automorphisms (`TauCeti.QuantumTorus.completedConjugationAction`), acting at each finite order by
conjugation by exponentials and intertwining coefficient maps.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(iii), for the completion of the positive subalgebra and the conjugation action.
-/

public section

namespace TauCeti.QuantumTorus

section CompletionMaps

variable {R S T L L' L'' : Type*} [CommRing R] [CommRing S] [CommRing T]
  [AddCommGroup L] [AddCommGroup L'] [AddCommGroup L'']
  {d : PositiveDegrees L} {e : PositiveDegrees L'} {f : PositiveDegrees L''}

section Lattice

variable (u : Rˣ) {Λ : LinearMap.BilinForm ℤ L} {Λ' : LinearMap.BilinForm ℤ L'}
  {Λ'' : LinearMap.BilinForm ℤ L''}

/-- Extend a form-preserving positive degree map to the completed positive subalgebras. -/
noncomputable def mapCompletionLattice (T : PositiveDegreeMap d e)
    (hΛ : ∀ a b, Λ' (T a) (T b) = Λ a b) :
    (positiveFiltration d u Λ).completion →ₐ[R] (positiveFiltration e u Λ').completion :=
  (positiveFiltration d u Λ).mapCompletionₐ (positiveFiltration e u Λ')
    (mapPositiveLattice u T.toAddMonoidHom T.mapsTo hΛ) T.modulus
    T.monotone_modulus (positiveFiltration_ideal_le_comap_mapPositiveLattice u T hΛ)

/-- The completed lattice map extends `mapPositiveLattice` on embedded elements. -/
@[simp]
theorem mapCompletionLattice_toCompletion (T : PositiveDegreeMap d e)
    (hΛ : ∀ a b, Λ' (T a) (T b) = Λ a b) (x : positiveSubalgebra d.monoid u Λ) :
    mapCompletionLattice u T hΛ ((positiveFiltration d u Λ).toCompletion x) =
      (positiveFiltration e u Λ').toCompletion
        (mapPositiveLattice u T.toAddMonoidHom T.mapsTo hΛ x) :=
  AlgFiltration.mapCompletionₐ_toCompletion ..

/-- At order `k`, the completed lattice map is the quotient map induced by `mapPositiveLattice`
from order `T.modulus k` of the source. -/
theorem projection_mapCompletionLattice (T : PositiveDegreeMap d e)
    (hΛ : ∀ a b, Λ' (T a) (T b) = Λ a b) (k : ℕ)
    (x : (positiveFiltration d u Λ).completion) :
    (positiveFiltration e u Λ').projection k (mapCompletionLattice u T hΛ x) =
      Ideal.quotientMap (I := (positiveFiltration d u Λ).ideal (T.modulus k + 1))
        ((positiveFiltration e u Λ').ideal (k + 1))
        (mapPositiveLattice u T.toAddMonoidHom T.mapsTo hΛ).toRingHom
        (positiveFiltration_ideal_le_comap_mapPositiveLattice u T hΛ k)
        ((positiveFiltration d u Λ).projection (T.modulus k) x) :=
  AlgFiltration.projection_mapCompletionₐ ..

/-- The completed lattice map of the identity is the identity. -/
@[simp]
theorem mapCompletionLattice_id :
    mapCompletionLattice u (PositiveDegreeMap.id d) (Λ := Λ) (Λ' := Λ) (fun _ _ ↦ by simp) =
      AlgHom.id R (positiveFiltration d u Λ).completion := by
  -- The restricted map and the cutoff modulus are the identities, so this is
  -- `AlgFiltration.mapCompletionₐ_id`.
  rw [mapCompletionLattice]
  convert AlgFiltration.mapCompletionₐ_id (positiveFiltration d u Λ) using 2
  · exact positiveSubalgebra_algHom_ext fun a ha ↦ by simp
  · exact funext PositiveDegreeMap.id_modulus

/-- Completed lattice maps compose functorially. -/
theorem mapCompletionLattice_comp (U : PositiveDegreeMap e f) (T : PositiveDegreeMap d e)
    (hΛ' : ∀ a b, Λ'' (U a) (U b) = Λ' a b) (hΛ : ∀ a b, Λ' (T a) (T b) = Λ a b) :
    (mapCompletionLattice u U hΛ').comp (mapCompletionLattice u T hΛ) =
      mapCompletionLattice u (U.comp T) (Λ := Λ) (Λ' := Λ'')
        (fun a b ↦ by
          simpa [PositiveDegreeMap.comp_apply] using (hΛ' (T a) (T b)).trans (hΛ a b)) := by
  -- This is `AlgFiltration.mapCompletionₐ_comp`, with the composite restricted map and modulus.
  rw [mapCompletionLattice, mapCompletionLattice, ← AlgFiltration.mapCompletionₐ_comp,
    mapCompletionLattice]
  congr 1
  · exact positiveSubalgebra_algHom_ext fun a ha ↦ by simp [PositiveDegreeMap.comp_apply]
  · exact funext fun k ↦ (PositiveDegreeMap.comp_modulus U T k).symm

end Lattice

section Coefficient

variable {u : Rˣ} {u' : Sˣ} {u'' : Tˣ} (Λ : LinearMap.BilinForm ℤ L)

/-- Extend a coefficient ring homomorphism continuously to the completed positive subalgebras. -/
noncomputable def mapCompletionRingHom (φ : R →+* S) (hφ : φ (u : R) = u') :
    (positiveFiltration d u Λ).completion →+* (positiveFiltration d u' Λ).completion :=
  (positiveFiltration d u Λ).mapCompletion (positiveFiltration d u' Λ)
    (mapPositiveRingHom Λ φ hφ) id monotone_id
    (fun k ↦ positiveFiltration_ideal_le_comap_mapPositiveRingHom Λ φ hφ (k + 1))

/-- The completed coefficient map extends `mapPositiveRingHom` on embedded elements. -/
@[simp]
theorem mapCompletionRingHom_toCompletion (φ : R →+* S) (hφ : φ (u : R) = u')
    (x : positiveSubalgebra d.monoid u Λ) :
    mapCompletionRingHom Λ φ hφ ((positiveFiltration d u Λ).toCompletion x) =
      (positiveFiltration d u' Λ).toCompletion (mapPositiveRingHom Λ φ hφ x) :=
  AlgFiltration.mapCompletion_toCompletion ..

/-- At order `k`, the completed coefficient map is the quotient map induced by
`mapPositiveRingHom`. -/
theorem projection_mapCompletionRingHom (φ : R →+* S) (hφ : φ (u : R) = u') (k : ℕ)
    (x : (positiveFiltration d u Λ).completion) :
    (positiveFiltration d u' Λ).projection k (mapCompletionRingHom (d := d) Λ φ hφ x) =
      Ideal.quotientMap (I := (positiveFiltration d u Λ).ideal (k + 1))
        ((positiveFiltration d u' Λ).ideal (k + 1)) (mapPositiveRingHom Λ φ hφ)
        (positiveFiltration_ideal_le_comap_mapPositiveRingHom (d := d) Λ φ hφ (k + 1))
        ((positiveFiltration d u Λ).projection k x) :=
  AlgFiltration.projection_mapCompletion ..

/-- The completed coefficient map of the identity is the identity. -/
@[simp]
theorem mapCompletionRingHom_id :
    mapCompletionRingHom (d := d) Λ (RingHom.id R) (rfl : RingHom.id R (u : R) = u) =
      RingHom.id (positiveFiltration d u Λ).completion := by
  rw [mapCompletionRingHom]
  simp only [mapPositiveRingHom_id]
  exact AlgFiltration.mapCompletion_id _

/-- Completed coefficient maps compose functorially. -/
theorem mapCompletionRingHom_comp (ψ : S →+* T) (hψ : ψ (u' : S) = u'')
    (φ : R →+* S) (hφ : φ (u : R) = u') :
    (mapCompletionRingHom (d := d) Λ ψ hψ).comp (mapCompletionRingHom (d := d) Λ φ hφ) =
      mapCompletionRingHom (d := d) Λ (ψ.comp φ) (by simp [hφ, hψ]) := by
  rw [mapCompletionRingHom, mapCompletionRingHom, ← AlgFiltration.mapCompletion_comp,
    mapCompletionRingHom]
  simp only [mapPositiveRingHom_comp]
  rfl

/-- Completed coefficient maps and completed lattice maps commute. -/
theorem mapCompletionRingHom_mapCompletionLattice {Λ' : LinearMap.BilinForm ℤ L'}
    (φ : R →+* S) (hφ : φ (u : R) = u') (T : PositiveDegreeMap d e)
    (hΛ : ∀ a b, Λ' (T a) (T b) = Λ a b) :
    (mapCompletionRingHom (d := e) Λ' φ hφ).comp (mapCompletionLattice u T hΛ).toRingHom =
      (mapCompletionLattice u' T hΛ).toRingHom.comp (mapCompletionRingHom (d := d) Λ φ hφ) := by
  have hcomp : (mapPositiveRingHom (P := e.monoid) Λ' φ hφ).comp
      (mapPositiveLattice u T.toAddMonoidHom T.mapsTo hΛ).toRingHom =
      (mapPositiveLattice u' T.toAddMonoidHom T.mapsTo hΛ).toRingHom.comp
        (mapPositiveRingHom (P := d.monoid) Λ φ hφ) :=
    positiveSubalgebra_ringHom_ext (fun r ↦ by simp) fun a ha ↦ by simp
  refine RingHom.ext fun x ↦ (positiveFiltration e u' Λ').completion_ext fun k ↦ ?_
  change (positiveFiltration e u' Λ').projection k
      (mapCompletionRingHom (d := e) Λ' φ hφ (mapCompletionLattice u T hΛ x)) =
    (positiveFiltration e u' Λ').projection k
      (mapCompletionLattice u' T hΛ (mapCompletionRingHom (d := d) Λ φ hφ x))
  rw [projection_mapCompletionRingHom, projection_mapCompletionLattice,
    projection_mapCompletionLattice, projection_mapCompletionRingHom]
  obtain ⟨a, ha⟩ :=
    Ideal.Quotient.mk_surjective ((positiveFiltration d u Λ).projection (T.modulus k) x)
  rw [← ha]
  simp only [Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun hcomp a)

end Coefficient

end CompletionMaps

section CompletionIdeal

variable {R L : Type*} [CommRing R] [AddCommGroup L] (d : PositiveDegrees L) (u : Rˣ)
  (Λ : LinearMap.BilinForm ℤ L)

/-- The image of a positive monomial with nonzero exponent lies in the first completion ideal. -/
theorem toCompletion_positiveMonomial_mem_completionIdeal_one {n : L} (hn : n ∈ d.monoid)
    (hn0 : n ≠ 0) :
    (positiveFiltration d u Λ).toCompletion (positiveMonomial d.monoid u Λ n hn) ∈
      (positiveFiltration d u Λ).completionIdeal 1 :=
  ((positiveFiltration d u Λ).toCompletion_mem_completionIdeal_iff 1 _).mpr
    (positiveMonomial_mem_positiveFiltration_ideal_one hn hn0)

end CompletionIdeal

section ConjugationAction

variable {R S L : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup L]

open scoped TauCeti.QuantumTorus

section Def

variable (d : PositiveDegrees L) (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L) [DecidableEq L]

/-- The completed BCH group of `strictlyPositiveSubmodule d u Λ` acts on the completed
positive subalgebra by `R`-algebra automorphisms. -/
noncomputable def completedConjugationAction :
    d.completedBCHGroup (fun n ↦ (strictlyPositiveGrading d u Λ n).restrictScalars ℚ) →*
      ((positiveFiltration d u Λ).completion ≃ₐ[R] (positiveFiltration d u Λ).completion) :=
  (positiveFiltration d u Λ).completedBCHAction d (strictlyPositiveGrading d u Λ)

/-- Conjugation on the positive completion is the completed BCH action of its positive grading. -/
theorem completedConjugationAction_eq_completedBCHAction :
    completedConjugationAction d u Λ =
      (positiveFiltration d u Λ).completedBCHAction d (strictlyPositiveGrading d u Λ) := (rfl)

/-- At order `k`, the completed conjugation action is the truncated BCH action of the order-`k`
projection of the group element on the order-`k` projection. -/
@[simp]
theorem projection_completedConjugationAction
    (g : d.completedBCHGroup (fun n ↦ (strictlyPositiveGrading d u Λ n).restrictScalars ℚ))
    (a : (positiveFiltration d u Λ).completion) (k : ℕ) :
    (positiveFiltration d u Λ).projection k (completedConjugationAction d u Λ g a) =
      (positiveFiltration d u Λ).truncatedBCHAction d (strictlyPositiveGrading d u Λ) k
        (CompletedGroup.projection k g) ((positiveFiltration d u Λ).projection k a) := by
  rw [completedConjugationAction_eq_completedBCHAction]
  exact (positiveFiltration d u Λ).projection_completedBCHAction
    d (strictlyPositiveGrading d u Λ) g a k

/-- On finite-order quotients, the completed conjugation action of `expToCompletion x` is
conjugation by the nilpotent exponential of `x`. -/
theorem projection_completedConjugationAction_expToCompletion
    (x : strictlyPositiveSubmodule d u Λ)
    (a : (positiveFiltration d u Λ).completion) (k : ℕ) :
    (positiveFiltration d u Λ).projection k
        (completedConjugationAction d u Λ
          (d.expToCompletion (fun n ↦ (strictlyPositiveGrading d u Λ n).restrictScalars ℚ) x)
          a) =
      IsNilpotent.exp (Ideal.Quotient.mk ((positiveFiltration d u Λ).ideal (k + 1)) x.val) *
        (positiveFiltration d u Λ).projection k a *
        IsNilpotent.exp
          (-(Ideal.Quotient.mk ((positiveFiltration d u Λ).ideal (k + 1)) x.val)) := by
  let Q := positiveSubalgebra d.monoid u Λ ⧸ (positiveFiltration d u Λ).ideal (k + 1)
  let qx : Q := Ideal.Quotient.mk ((positiveFiltration d u Λ).ideal (k + 1)) x.val
  let _ : LieRing Q := LieRing.ofAssociativeRing
  let _ : LieAlgebra R Q := LieAlgebra.ofAssociativeAlgebra
  rw [projection_completedConjugationAction, PositiveDegrees.projection_expToCompletion,
    AlgFiltration.truncatedBCHAction_apply]
  dsimp only
  rw [BCHGroup.log_exp, LieIdeal.mkQ_apply, PositiveDegrees.truncatedRestrictScalarsEquiv_mk,
    AlgFiltration.truncatedExpLieAction_mk, AlgFiltration.quotientExpLieAction_apply]
  have hact : (positiveFiltration d u Λ).quotientLieAction d
      (strictlyPositiveGrading d u Λ) k x = LieAlgebra.ad R Q qx := by
    apply LinearMap.ext
    intro z
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [AlgFiltration.quotientLieAction_mk, LieAlgebra.ad_apply, Ring.lie_def,
      strictlyPositiveSubmodule_lie_eq]
    exact ((Ideal.Quotient.mk ((positiveFiltration d u Λ).ideal (k + 1))).map_sub _ _).trans
      (by simp only [map_mul]; rfl)
  have hnil_x : IsNilpotent qx :=
    ⟨k + 1, (positiveFiltration d u Λ).mk_pow_eq_zero_of_mem_ideal_one
      (val_mem_positiveFiltration_ideal_one x) (k + 1)⟩
  have had : IsNilpotent (LieAlgebra.ad R Q qx) := LieAlgebra.ad_nilpotent_of_nilpotent hnil_x
  rw [hact, ← expAd_apply _ had, expAd_apply_eq_exp_mul_exp_neg (K := R) hnil_x]

end Def

section Naturality

variable (d : PositiveDegrees L) (Λ : LinearMap.BilinForm ℤ L)
  [CommRing S] [Algebra ℚ S] {u : Rˣ} {u' : Sˣ}

private theorem quotientMap_quotientExpLieAction [DecidableEq L]
    (φ : R →+* S) (hφ : φ (u : R) = u') (k : ℕ)
    (x : strictlyPositiveSubmodule d u Λ) (b : positiveSubalgebra d.monoid u Λ) :
    Ideal.quotientMap (I := (positiveFiltration d u Λ).ideal (k + 1))
        ((positiveFiltration d u' Λ).ideal (k + 1))
        (mapPositiveRingHom Λ φ hφ)
        (positiveFiltration_ideal_le_comap_mapPositiveRingHom (d := d) Λ φ hφ (k + 1))
        ((positiveFiltration d u Λ).quotientExpLieAction d (strictlyPositiveGrading d u Λ) k x
          (Ideal.Quotient.mk ((positiveFiltration d u Λ).ideal (k + 1)) b)) =
      (positiveFiltration d u' Λ).quotientExpLieAction d (strictlyPositiveGrading d u' Λ) k
        (mapStrictlyPositiveLieHom d Λ φ hφ x)
        (Ideal.quotientMap (I := (positiveFiltration d u Λ).ideal (k + 1))
          ((positiveFiltration d u' Λ).ideal (k + 1))
          (mapPositiveRingHom Λ φ hφ)
          (positiveFiltration_ideal_le_comap_mapPositiveRingHom (d := d) Λ φ hφ (k + 1))
          (Ideal.Quotient.mk ((positiveFiltration d u Λ).ideal (k + 1)) b)) := by
  simp only [AlgFiltration.quotientExpLieAction_apply]
  refine Module.End.map_exp _
    ((positiveFiltration d u Λ).isNilpotent_quotientLieAction d
      (strictlyPositiveGrading d u Λ) k x)
    ((positiveFiltration d u' Λ).isNilpotent_quotientLieAction d
      (strictlyPositiveGrading d u' Λ) k (mapStrictlyPositiveLieHom d Λ φ hφ x))
    (Ideal.quotientMap (I := (positiveFiltration d u Λ).ideal (k + 1))
      ((positiveFiltration d u' Λ).ideal (k + 1)) (mapPositiveRingHom Λ φ hφ)
      (positiveFiltration_ideal_le_comap_mapPositiveRingHom (d := d) Λ φ hφ (k + 1))).toAddMonoidHom
    (fun z ↦ ?_) _
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
  rw [AlgFiltration.quotientLieAction_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
    AlgFiltration.quotientLieAction_mk, strictlyPositiveSubmodule_lie_eq,
    strictlyPositiveSubmodule_lie_eq, val_mapStrictlyPositiveLieHom]
  congr 1
  simp only [map_sub, map_mul]

end Naturality

end ConjugationAction

section NaturalityCompleted

open scoped TauCeti.QuantumTorus

/-- Coefficient ring maps between rings in the same universe intertwine the completed conjugation
actions. -/
theorem mapCompletionRingHom_completedConjugationAction {R S : Type u_1} {L : Type u_2}
    [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] [AddCommGroup L]
    (d : PositiveDegrees L) (Λ : LinearMap.BilinForm ℤ L) {u : Rˣ} {u' : Sˣ}
    [DecidableEq L] (φ : R →+* S) (hφ : φ (u : R) = u')
    (g : d.completedBCHGroup (fun n ↦ (strictlyPositiveGrading d u Λ n).restrictScalars ℚ))
    (a : (positiveFiltration d u Λ).completion) :
    mapCompletionRingHom (d := d) Λ φ hφ (completedConjugationAction d u Λ g a) =
      completedConjugationAction d u' Λ
        ((mapStrictlyPositiveLieHom d Λ φ hφ).completedMap g)
        (mapCompletionRingHom (d := d) Λ φ hφ a) := by
  apply (positiveFiltration d u' Λ).completion_ext
  intro k
  rw [projection_mapCompletionRingHom, projection_completedConjugationAction,
    projection_completedConjugationAction, GradedLieHom.projection_completedMap]
  set gk : BCHGroup (d.truncatedLie (fun n ↦ (strictlyPositiveGrading d u Λ n).restrictScalars ℚ)
      ((PositiveDegreeMap.id d).modulus k)) :=
    CompletedGroup.projection ((PositiveDegreeMap.id d).modulus k) g
  obtain ⟨x, hx⟩ := (d.degreeIdeal (fun n ↦ (strictlyPositiveGrading d u Λ n).restrictScalars ℚ)
    ((PositiveDegreeMap.id d).modulus k)).surjective_mkQ (BCHGroup.log gk)
  have hgk : gk = BCHGroup.exp (Submodule.Quotient.mk x) := by
    rw [← BCHGroup.exp_log gk, ← hx, LieIdeal.mkQ_apply]
  have hgk' : CompletedGroup.projection ((PositiveDegreeMap.id d).modulus k) g = gk := rfl
  have hgk_k : CompletedGroup.projection k g = BCHGroup.exp (Submodule.Quotient.mk x) := by
    have hle : k ≤ (PositiveDegreeMap.id d).modulus k :=
      (PositiveDegreeMap.id_modulus (d := d) k).ge
    rw [← BCHGroup.truncationMap_projection d _ hle g, hgk', hgk, BCHGroup.truncationMap_exp]
    exact congrArg BCHGroup.exp (PositiveDegrees.truncationMap_mk _ _ hle x)
  have hmap : BCHGroup.map
        (((mapStrictlyPositiveLieHom d Λ φ hφ).truncatedMap k le_rfl).restrictScalars ℚ) gk =
      BCHGroup.exp (Submodule.Quotient.mk (mapStrictlyPositiveLieHom d Λ φ hφ x)) := by
    rw [hgk, BCHGroup.map_exp]
    congr 1
    exact (LieHom.restrictScalars_apply _ _).trans
      ((mapStrictlyPositiveLieHom d Λ φ hφ).truncatedMap_mk k le_rfl x)
  rw [hgk_k, hmap, AlgFiltration.truncatedBCHAction_apply, AlgFiltration.truncatedBCHAction_apply]
  dsimp only
  rw [BCHGroup.log_exp, BCHGroup.log_exp, PositiveDegrees.truncatedRestrictScalarsEquiv_mk,
    PositiveDegrees.truncatedRestrictScalarsEquiv_mk,
    AlgFiltration.truncatedExpLieAction_mk, AlgFiltration.truncatedExpLieAction_mk]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((positiveFiltration d u Λ).projection k a)
  rw [← hb, projection_mapCompletionRingHom, ← hb]
  exact quotientMap_quotientExpLieAction d Λ φ hφ k x b

end NaturalityCompleted

end TauCeti.QuantumTorus
