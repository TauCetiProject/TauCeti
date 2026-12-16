/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
import TauCeti.Algebra.Module.LinearMap.End

/-!
# Rescaling the root vectors of a pinning

A pinning (`TauCeti.Pinning`) of a reductive group `G` over a ring `R` with connected spectrum
consists of a split maximal torus `T`, a Borel subgroup `B ⊇ T` and, for every simple root `α` of
`(T, B)`, a generator `X_α` of the root space `𝔤_α`, which is free of rank one. This file
describes all the pinnings with a given torus and Borel subgroup: they differ by a unit of `R` at
each simple root.

For a family `c` of units of `R`, `P.rescale c` is the pinning with the torus and the Borel
subgroup of `P` and with root vectors `c α • X_α`. The family is indexed by all the characters of
the torus, although only its values at the simple roots matter
(`TauCeti.Pinning.rescale_eq_rescale_iff`): the simple roots of a pinning are read off from its
torus and its Borel subgroup, so a family indexed by them would have a type depending on the
pinning, whereas a family on the character lattice can be composed, transported and base-changed
without change of index. The values `χ ↦ χ(t)` of the characters at a point `t` of the torus are
such a family.

* Rescaling is an action of the group of unit families: `P.rescale 1 = P` and
  `(P.rescale c).rescale d = P.rescale (c * d)`.
* It is free and transitive on the pinnings with a given torus and Borel subgroup, up to the
  values of the family away from the simple roots: `P.rescale c = P.rescale d` exactly when `c`
  and `d` agree at the simple roots, and every pinning `Q` with the torus and the Borel subgroup
  of `P` is `P.rescale c` for some `c` (`TauCeti.Pinning.exists_rescale_eq`).
* Only units occur: for scalars `a α` in `R`, the vectors `a α • X_α` are the root vectors of a
  pinning with the torus and the Borel subgroup of `P` exactly when `a α` is a unit for every
  simple root `α` (`TauCeti.Pinning.exists_rootVector_eq_smul_iff`). So, when there is a simple
  root, doubling the root vectors gives a different pinning over a ring in which `2` is invertible
  and different from `1`, while over a ring in which `2` is not invertible the doubled root
  vectors are those of no pinning.
* Rescaling commutes with transport along isomorphisms of coordinate Hopf algebras
  (`TauCeti.Pinning.comapOfIso_rescale`) and with base change, where the units are mapped to the
  new base ring (`TauCeti.Pinning.baseChange_rescale`).

## Main declarations

* `TauCeti.Pinning.rescale`: the pinning with rescaled root vectors, with
  `TauCeti.Pinning.rescale_rootVector`.
* `TauCeti.Pinning.rescale_one` and `TauCeti.Pinning.rescale_rescale`: rescaling is a group
  action.
* `TauCeti.Pinning.rescale_eq_rescale_iff` and `TauCeti.Pinning.rescale_eq_self_iff`: rescaling
  depends exactly on the units at the simple roots.
* `TauCeti.Pinning.exists_rescale_eq`: two pinnings with the same torus and Borel subgroup differ
  by a rescaling.
* `TauCeti.Pinning.exists_rootVector_eq_smul_iff`: multiples of the root vectors are the root
  vectors of a pinning exactly when the scalars are units.
* `TauCeti.Pinning.comapOfIso_rescale` and `TauCeti.Pinning.baseChange_rescale`: compatibility
  with transport along isomorphisms and with base change.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1 and Remark 6.1.2.
* SGA 3, Exposé XXIII, 1.1 (épinglages).
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

namespace Pinning

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum R)] {r : ℕ}

/-- **Rescaling a pinning** by a family `c` of units of the base ring, indexed by the characters
of the torus: the torus and the Borel subgroup are unchanged, and the root vector at a simple root
`α` is multiplied by `c α`. Only the values of `c` at the simple roots matter
(`TauCeti.Pinning.rescale_eq_rescale_iff`). -/
noncomputable def rescale (P : Pinning R H r) (c : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ) :
    Pinning R H r where
  reductive := P.reductive
  torus := P.torus
  borel := P.borel
  isBorel := P.isBorel
  borel_le_torus := P.borel_le_torus
  rootSpaceEquiv α := (LinearEquiv.smulOfUnit (c α.val)).trans (P.rootSpaceEquiv α)

/-- Rescaling does not change the torus of a pinning. -/
@[simp]
theorem rescale_torus (P : Pinning R H r) (c : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ) :
    (P.rescale c).torus = P.torus :=
  (rfl)

/-- Rescaling does not change the Borel subgroup of a pinning. -/
@[simp]
theorem rescale_borel (P : Pinning R H r) (c : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ) :
    (P.rescale c).borel = P.borel :=
  (rfl)

/-- The simple roots of a rescaled pinning are those of the original pinning. -/
theorem isSimpleRoot_rescale_iff (P : Pinning R H r) (c : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ)
    (α : ULift.{u} (Fin r) →₀ ℤ) :
    (P.rescale c).torus.IsSimpleRoot (P.rescale c).borel α ↔ P.torus.IsSimpleRoot P.borel α := by
  rw [rescale_torus, rescale_borel]

/-- **The root vectors of a rescaled pinning** are the root vectors of the original pinning, at
the same simple roots, multiplied by the given units. -/
theorem rescale_rootVector (P : Pinning R H r) (c : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ)
    (α : {α // (P.rescale c).torus.IsSimpleRoot (P.rescale c).borel α}) :
    (P.rescale c).rootVector α =
      c α.val • P.rootVector ⟨α.val, (P.isSimpleRoot_rescale_iff c _).mp α.property⟩ := by
  rw [Units.smul_def, ← coe_rootSpaceEquiv_apply, rootVector_def]
  -- The trivialization of `P.rescale c` is multiplication by `c α` followed by the trivialization
  -- of `P`, and `c α • 1 = c α` in `R`. Its codomain is stated for `(P.rescale c).torus`, which is
  -- not syntactically `P.torus`, so `LinearEquiv.trans_apply` does not rewrite it.
  exact congrArg (fun x : R ↦ (P.rootSpaceEquiv ⟨α.val, _⟩ x).val) (mul_one (c α.val : R))

/-- The trivializations of a rescaled pinning are those of the original pinning, at the same
simple roots, precomposed with multiplication by the given units. -/
@[simp]
theorem coe_rescale_rootSpaceEquiv_apply (P : Pinning R H r)
    (c : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ)
    (α : {α // (P.rescale c).torus.IsSimpleRoot (P.rescale c).borel α}) (x : R) :
    ((P.rescale c).rootSpaceEquiv α x : Module.Dual R (Bialgebra.CotangentSpace R H)) =
      P.rootSpaceEquiv ⟨α.val, (P.isSimpleRoot_rescale_iff c _).mp α.property⟩
        (c α.val * x) := by
  rw [coe_rootSpaceEquiv_apply, coe_rootSpaceEquiv_apply, rescale_rootVector, Units.smul_def,
    smul_smul, mul_comm]

/-- Rescaling by the trivial family of units does not change a pinning. -/
@[simp]
theorem rescale_one (P : Pinning R H r) : P.rescale 1 = P :=
  ext_rootVector (rescale_torus P 1) (rescale_borel P 1) fun α _ _ ↦ by
    rw [rescale_rootVector, Pi.one_apply, one_smul]

/-- Rescaling twice is rescaling by the product of the two families of units. -/
@[simp]
theorem rescale_rescale (P : Pinning R H r) (c d : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ) :
    (P.rescale c).rescale d = P.rescale (c * d) :=
  ext_rootVector (by rw [rescale_torus, rescale_torus, rescale_torus])
    (by rw [rescale_borel, rescale_borel, rescale_borel]) fun α _ _ ↦ by
      rw [rescale_rootVector, rescale_rootVector, rescale_rootVector, Pi.mul_apply, smul_smul,
        mul_comm]

/-- **Rescaling depends exactly on the units at the simple roots**: two families of units rescale
a pinning to the same pinning if and only if they agree at every simple root. -/
theorem rescale_eq_rescale_iff (P : Pinning R H r) (c d : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ) :
    P.rescale c = P.rescale d ↔ ∀ α, P.torus.IsSimpleRoot P.borel α → c α = d α := by
  refine ⟨fun h α hα ↦ ?_, fun h ↦ ?_⟩
  · have hv := rootVector_congr h α ((P.isSimpleRoot_rescale_iff c α).mpr hα)
      ((P.isSimpleRoot_rescale_iff d α).mpr hα)
    rw [rescale_rootVector, rescale_rootVector, Units.smul_def, Units.smul_def] at hv
    exact Units.ext (P.smul_rootVector_injective ⟨α, hα⟩ hv)
  · refine ext_rootVector (by rw [rescale_torus, rescale_torus])
      (by rw [rescale_borel, rescale_borel]) fun α hc _ ↦ ?_
    rw [rescale_rootVector, rescale_rootVector, h α ((P.isSimpleRoot_rescale_iff c α).mp hc)]

/-- A family of units rescales a pinning to itself if and only if it is trivial at every simple
root. -/
theorem rescale_eq_self_iff (P : Pinning R H r) (c : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ) :
    P.rescale c = P ↔ ∀ α, P.torus.IsSimpleRoot P.borel α → c α = 1 := by
  simpa using P.rescale_eq_rescale_iff c 1

/-- **Two pinnings with the same torus and the same Borel subgroup differ by a rescaling.** By
`TauCeti.Pinning.rescale_eq_rescale_iff` the units of the rescaling are determined at the simple
roots. -/
theorem exists_rescale_eq {P Q : Pinning R H r} (htorus : P.torus = Q.torus)
    (hborel : P.borel = Q.borel) : ∃ c : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ, P.rescale c = Q := by
  classical
  obtain ⟨hred, T, B, hB, hle, e⟩ := P
  obtain ⟨_, T', B', _, _, e'⟩ := Q
  dsimp only at htorus hborel
  subst htorus hborel
  -- At a simple root `α` the two trivializations `e α` and `e' α` of the root space differ by an
  -- automorphism of `R`, which is multiplication by the unit `(e α)⁻¹ (e' α 1)`.
  refine ⟨fun α ↦ if h : T.IsSimpleRoot B α then
    ((e' ⟨α, h⟩).trans (e ⟨α, h⟩).symm).isUnit_apply_one.unit else 1, ?_⟩
  refine ext_rootVector rfl rfl fun α hP hQ ↦ ?_
  rw [rescale_rootVector, dite_eq_left hQ, Units.smul_def, IsUnit.unit_spec,
    ← coe_rootSpaceEquiv_apply, rootVector_def, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

/-- **Multiples of the root vectors of a pinning are the root vectors of a pinning exactly when
the scalars are units.** Let `a` be a family of elements of the base ring indexed by the characters
of the torus. There is a pinning with the torus and the Borel subgroup of `P` whose root vector at
every simple root `α` is `a α • X_α` if and only if `a α` is a unit for every simple root `α`. -/
theorem exists_rootVector_eq_smul_iff (P : Pinning R H r) (a : (ULift.{u} (Fin r) →₀ ℤ) → R) :
    (∃ Q : Pinning R H r, P.torus = Q.torus ∧ P.borel = Q.borel ∧
        ∀ α (hQ : Q.torus.IsSimpleRoot Q.borel α) (hP : P.torus.IsSimpleRoot P.borel α),
          Q.rootVector ⟨α, hQ⟩ = a α • P.rootVector ⟨α, hP⟩) ↔
      ∀ α, P.torus.IsSimpleRoot P.borel α → IsUnit (a α) := by
  classical
  constructor
  · rintro ⟨Q, htorus, hborel, hQ⟩ α hα
    obtain ⟨c, rfl⟩ := exists_rescale_eq htorus hborel
    have hv := hQ α ((P.isSimpleRoot_rescale_iff c α).mpr hα) hα
    rw [rescale_rootVector, Units.smul_def] at hv
    rw [← P.smul_rootVector_injective ⟨α, hα⟩ hv]
    exact (c α).isUnit
  · intro ha
    refine ⟨P.rescale fun α ↦ if h : P.torus.IsSimpleRoot P.borel α then (ha α h).unit else 1,
      (rescale_torus P _).symm, (rescale_borel P _).symm, fun α hQ hP ↦ ?_⟩
    rw [rescale_rootVector, dite_eq_left hP, Units.smul_def, IsUnit.unit_spec]

/-- **Rescaling commutes with transport along isomorphisms** of coordinate Hopf algebras, with the
same family of units: the simple roots of the transported pinning are those of the original
pinning. -/
theorem comapOfIso_rescale {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L]
    [Algebra.Smooth R L] (P : Pinning R L r) (c : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ) (e : H ≅ L) :
    (P.rescale c).comapOfIso e = (P.comapOfIso e).rescale c :=
  ext_rootVector (by rw [comapOfIso_torus, rescale_torus, rescale_torus, comapOfIso_torus])
    (by simp only [comapOfIso_borel, rescale_borel]) fun α _ _ ↦ by
      rw [comapOfIso_rootVector, rescale_rootVector, rescale_rootVector, comapOfIso_rootVector,
        Units.smul_def, Units.smul_def, map_smul]

/-- **Rescaling commutes with base change** along an injective map `R → S` to a ring with
connected spectrum: the base change of a rescaled pinning is the base-changed pinning, rescaled by
the images in `S` of the units. -/
theorem baseChange_rescale (S : Type u) [CommRing S] [Algebra R S] [FaithfulSMul R S]
    [ConnectedSpace (PrimeSpectrum S)] (P : Pinning R H r)
    (c : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ) :
    (P.rescale c).baseChange S =
      (P.baseChange S).rescale fun α ↦ Units.map (algebraMap R S : R →* S) (c α) :=
  ext_rootVector (by rw [baseChange_torus, rescale_torus, rescale_torus, baseChange_torus])
    (by rw [baseChange_borel, rescale_borel, rescale_borel, baseChange_borel]) fun α _ _ ↦ by
      rw [baseChange_rootVector, rescale_rootVector, rescale_rootVector, baseChange_rootVector,
        Units.smul_def, Units.smul_def, Units.coe_map, MonoidHom.coe_ofClass, ← map_smul,
        algebraMap_smul, TensorProduct.tmul_smul]

end Pinning

end TauCeti
