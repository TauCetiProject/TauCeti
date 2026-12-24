/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.PointConjugation
import TauCeti.GroupTheory.Divisible.Extension

/-!
# Conjugacy of pinnings by the points of the torus

Let `P` be a pinning (`TauCeti.Pinning`) of a reductive group `G = Spec H` over a ring `R` with
connected spectrum, with torus `T` and Borel subgroup `B`. An `R`-point `t` of `T` acts on the
pinnings with torus `T` and Borel subgroup `B` through the inner automorphism that it gives
(`TauCeti.Pinning.comapOfIso_innerConjugationIso`): it multiplies the root vector at each simple
root `α` by `α(t)`. This file determines the orbits and the stabilizers of this action.

The values of the simple roots at the points of the torus form a homomorphism
`T(R) → ∏_α Rˣ`, `TauCeti.SplitMaximalTorus.simpleRootValues`.

* Two points of `T` carry `P` to the same pinning exactly when the simple roots have the same values
  at both. So the points that carry `P` to a given pinning, if there are any, form a coset of the
  kernel of `simpleRootValues`, the subgroup of the points at which every simple root has the
  value `1`.
* Some point of `T` carries `P` to its rescaling by a family `c` of units exactly when the values
  of `c` at the simple roots are in the image of `simpleRootValues`. Since every pinning with torus
  `T` and Borel subgroup `B` is a rescaling of `P`, the action is transitive exactly when
  `simpleRootValues` is surjective.

For a split maximal torus and any closed subgroup `B`, the map `simpleRootValues` is surjective if
the unit group `Rˣ` is divisible and the simple roots are linearly independent over `ℤ` in the
character lattice: a character of the sublattice which the simple roots generate extends to the
whole lattice. For an arbitrary `B` the simple roots can be dependent: in `SL₂`, with `B` the whole
group, they are `α` and `-α`. The independence for the Borel subgroup of a pinning is not proved
here.

The unit group of an algebraically closed field is divisible
(`TauCeti.IsAlgClosed.unitsIsRootableByNat`). Divisibility cannot be omitted: over `ℚ` the simple
root of `SL₂` takes only squares as values, so the pinning with the root vector `2 E₁₂` is not
conjugate to the standard one by a point of the diagonal torus. The equality of the tori is that of
the parametrized tori, which includes their coordinate maps and not only their defining ideals.

## Main declarations

* `TauCeti.SplitMaximalTorus.simpleRootValues`: the values of the simple roots at the points of a
  split maximal torus, with `TauCeti.SplitMaximalTorus.mem_ker_simpleRootValues_iff`.
* `TauCeti.SplitMaximalTorus.exists_charOfPoint_eq_of_isSimpleRoot`: there is a point of the torus
  with prescribed values of the simple roots. Equivalently, `simpleRootValues` is surjective
  (`TauCeti.SplitMaximalTorus.simpleRootValues_surjective`).
* `TauCeti.Pinning.exists_comapOfIso_innerConjugationIso_eq_rescale_iff`: a pinning is conjugate to
  its rescaling by a family of units, by a point of the torus, exactly when these units are the
  values of the simple roots at a point.
* `TauCeti.Pinning.forall_exists_comapOfIso_innerConjugationIso_eq_iff`: all the pinnings with the
  same torus and the same Borel subgroup are conjugate by points of the torus exactly when
  `simpleRootValues` is surjective.
* `TauCeti.Pinning.setOf_comapOfIso_innerConjugationIso_eq`: the points of the torus that carry one
  pinning to another form a coset of the kernel of `simpleRootValues`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1, Theorem 6.1.17 and §7.1.
* SGA 3, Exposé XXIII, 1.1 (épinglages).
-/

public section

open CategoryTheory WithConv
open scoped Pointwise

namespace TauCeti

universe u

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}

namespace SplitMaximalTorus

variable [Module.Projective R (Bialgebra.CotangentSpace R H)] (T : SplitMaximalTorus R H r)
  (B : HopfIdeal R H)

/-- **The values of the simple roots at the points of the torus**, as a homomorphism from the group
of `R`-points of a split maximal torus to the families of units of `R` indexed by the simple
roots. -/
noncomputable def simpleRootValues :
    WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R) →*
      ({α // T.IsSimpleRoot B α} → Rˣ) :=
  MonoidHom.pi fun α ↦ (MonoidHom.eval (Multiplicative.ofAdd α.val)).comp
    DiagonalizableGroup.pointsMulEquiv.toMonoidHom

/-- The value of `simpleRootValues` at a point `t` and a simple root `α` is `α(t)`. -/
@[simp]
theorem simpleRootValues_apply
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R))
    (α : {α // T.IsSimpleRoot B α}) :
    T.simpleRootValues B t α =
      DiagonalizableGroup.charOfPoint t.ofConv (Multiplicative.ofAdd α.val) :=
  (rfl)

/-- The kernel of `simpleRootValues` consists of the points of the torus at which every simple root
has the value `1`. -/
theorem mem_ker_simpleRootValues_iff
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R)) :
    t ∈ (T.simpleRootValues B).ker ↔ ∀ α, T.IsSimpleRoot B α →
      DiagonalizableGroup.charOfPoint t.ofConv (Multiplicative.ofAdd α) = 1 := by
  simp [funext_iff]

variable {T B} [IsRootableBy Rˣ ℕ]

/-- **A point of the torus with prescribed values of the simple roots.** Let the unit group of `R`
be divisible and let the simple roots be linearly independent over `ℤ` in the character lattice.
For every family `c` of units, indexed by the characters, there is a point `t` of the torus with
`α(t) = c α` for every simple root `α`. -/
theorem exists_charOfPoint_eq_of_isSimpleRoot
    (h : LinearIndepOn ℤ id {α | T.IsSimpleRoot B α}) (c : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ) :
    ∃ t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R),
      ∀ α, T.IsSimpleRoot B α →
        DiagonalizableGroup.charOfPoint t.ofConv (Multiplicative.ofAdd α) = c α := by
  obtain ⟨ψ, hψ⟩ := LinearIndependent.exists_monoidHom_apply_eq h fun α ↦ c α.val
  refine ⟨DiagonalizableGroup.pointsMulEquiv.symm ψ, fun α hα ↦ ?_⟩
  rw [← DiagonalizableGroup.pointsMulEquiv_apply, MulEquiv.apply_symm_apply]
  exact hψ ⟨α, hα⟩

/-- If the unit group of `R` is divisible and the simple roots are linearly independent over `ℤ`
in the character lattice, then every family of units indexed by the simple roots is the family of
their values at a point of the torus. -/
theorem simpleRootValues_surjective (h : LinearIndepOn ℤ id {α | T.IsSimpleRoot B α}) :
    Function.Surjective (T.simpleRootValues B) := fun c ↦ by
  obtain ⟨t, ht⟩ := exists_charOfPoint_eq_of_isSimpleRoot h (Function.extend Subtype.val c 1)
  exact ⟨t, funext fun α ↦ by
    rw [simpleRootValues_apply, ht _ α.property, Subtype.val_injective.extend_apply]⟩

end SplitMaximalTorus

namespace Pinning

variable [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum R)] {P Q : Pinning R H r}

/-- **Two points of the torus carry a pinning to the same pinning exactly when every simple root has
the same value at both.** -/
theorem comapOfIso_innerConjugationIso_eq_comapOfIso_innerConjugationIso_iff
    (P : Pinning R H r)
    (s t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R)) :
    P.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom s)) =
        P.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom t)) ↔
      P.torus.simpleRootValues P.borel s = P.torus.simpleRootValues P.borel t := by
  rw [comapOfIso_innerConjugationIso, comapOfIso_innerConjugationIso, rescale_eq_rescale_iff]
  simp [funext_iff]

/-- **A pinning is conjugate to its rescaling by a family `c` of units, by a point of the torus,
exactly when the values of `c` at the simple roots are the values of the simple roots at a point of
the torus.** -/
theorem exists_comapOfIso_innerConjugationIso_eq_rescale_iff (P : Pinning R H r)
    (c : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ) :
    (∃ t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R),
      P.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom t)) =
        P.rescale c) ↔
      (fun α : {α // P.torus.IsSimpleRoot P.borel α} ↦ c α.val) ∈
        Set.range (P.torus.simpleRootValues P.borel) := by
  refine exists_congr fun t ↦ ?_
  rw [eq_comm, rescale_eq_comapOfIso_innerConjugationIso_iff]
  simp [funext_iff]

/-- **The points of the torus act transitively on the pinnings with a given torus and Borel subgroup
exactly when the simple roots take all families of units as values.** The equality of the tori
includes that of their coordinate maps. For a sufficient condition see
`TauCeti.SplitMaximalTorus.simpleRootValues_surjective`. -/
theorem forall_exists_comapOfIso_innerConjugationIso_eq_iff (P : Pinning R H r) :
    (∀ Q : Pinning R H r, P.torus = Q.torus → P.borel = Q.borel →
      ∃ t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R),
        P.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom t)) =
          Q) ↔
      Function.Surjective (P.torus.simpleRootValues P.borel) := by
  refine ⟨fun h c ↦ ?_, fun h Q htorus hborel ↦ ?_⟩
  · obtain ⟨t, ht⟩ := (P.exists_comapOfIso_innerConjugationIso_eq_rescale_iff
      (Function.extend Subtype.val c 1)).mp (h _ (rescale_torus P _).symm (rescale_borel P _).symm)
    exact ⟨t, ht.trans (funext fun α ↦ Subtype.val_injective.extend_apply _ _ α)⟩
  · obtain ⟨c, rfl⟩ := exists_rescale_eq htorus hborel
    exact (P.exists_comapOfIso_innerConjugationIso_eq_rescale_iff c).mpr (h _)

/-- **The points of the torus that carry a pinning `P` to a pinning `Q` form a coset** of the
subgroup of the points at which every simple root has the value `1`: if `t` is one of them, the
others are the products of `t` with the points of that subgroup. -/
theorem setOf_comapOfIso_innerConjugationIso_eq
    {t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R)}
    (ht : P.comapOfIso
      (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom t)) = Q) :
    {s : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R) |
        P.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom s)) =
          Q} =
      t • SetLike.coe (P.torus.simpleRootValues P.borel).ker := by
  subst ht
  ext s
  rw [Set.mem_ofPred_eq, comapOfIso_innerConjugationIso_eq_comapOfIso_innerConjugationIso_iff]
  -- Applied as a term: the convolution multiplication on points is not syntactically that of the
  -- group structure in `mem_leftCoset_iff`, so the lemma does not rewrite.
  exact (MonoidHom.eq_iff _).trans (mem_leftCoset_iff t).symm

end Pinning

end TauCeti
