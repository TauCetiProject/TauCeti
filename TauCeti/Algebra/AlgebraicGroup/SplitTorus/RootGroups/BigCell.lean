/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite

/-!
# The factors of a product in `U₋ᵢ T Uᵢ`

Let `G` be an affine group of finite type over a ring `R` with a split maximal torus `T` and root
groups `x_i : 𝔾ₐ → G` (`TauCeti.SplitMaximalTorus.RootGroups`). For a root `i` the coroot `α_i^∨`
contracts the root group of `i`, its opposite contracts that of `-i`, and it centralizes `T`. So the
three factors of a product `x_{-i}(b) t x_i(a)` with `t` in `T` are unique.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mem_unipotent`: the coroot `α_i^∨` contracts the
  root group of `α_i`.
* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mul_mapDomain_mul_rootPoints_inj`: **uniqueness
  of the factors in `U₋ᵢ T Uᵢ`**.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21 (root groups).
-/

public section

open WithConv

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] {T : SplitMaximalTorus R H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)
  {A : Type*} [CommRing A] [Algebra R A]

variable (A) in
/-- The coroot `α_i^∨` contracts the root group of `α_i`. -/
theorem rootPoints_mem_unipotent (i : ι) (a : A) :
    D.rootPoints i (.ofAdd a) ∈ Cocharacter.unipotent A (T.cocharacter P (P.coroot i)) := by
  rw [rootPoints_ofAdd, cocharacter_def]
  refine (D.hasConjugationWeight i).mapDomain_mem_unipotent_cocharacter ?_ a
  have h := P.toLinearMap.pairing_coweightCocharacter (.ofAdd (P.root i)) (P.coroot i)
  rw [toAdd_ofAdd, P.root_coroot_eq_pairing, P.pairing_same] at h
  exact two_pos.trans_eq h.symm

/-- **The factors of a product in `U₋ᵢ T Uᵢ` are unique**: the point `x_{-i}(b) t x_i(a)` determines
`a`, `b` and the point `t` of the torus. -/
theorem rootPoints_mul_mapDomain_mul_rootPoints_inj (i : ι) {a a' b b' : A}
    {t t' : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A)} :
    D.rootPoints (P.reflectionPerm i i) (.ofAdd b) * T.coordinateMap.hom.mapDomain t *
        D.rootPoints i (.ofAdd a) =
      D.rootPoints (P.reflectionPerm i i) (.ofAdd b') * T.coordinateMap.hom.mapDomain t' *
        D.rootPoints i (.ofAdd a') ↔ b = b' ∧ t = t' ∧ a = a' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have hneg (b : A) : D.rootPoints (P.reflectionPerm i i) (.ofAdd b) ∈
      Cocharacter.unipotent A (T.cocharacter P (P.coroot i)).oppositeCocharacter := by
    rw [← cocharacter_neg, ← P.coreflection_apply_self, ← P.coroot_reflectionPerm]
    exact D.rootPoints_mem_unipotent A _ b
  have hlevi (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A)) :
      T.coordinateMap.hom.mapDomain t ∈ Cocharacter.levi A (T.cocharacter P (P.coroot i)) := by
    rw [cocharacter_def]
    exact T.coordinateMap.hom.mapDomain_mem_levi_cocharacter _ t
  obtain ⟨hb, ht, ha⟩ := Cocharacter.eq_of_unipotent_mul_levi_mul_unipotent_eq (hneg b) (hneg b')
    (hlevi t) (hlevi t') (D.rootPoints_mem_unipotent A i a) (D.rootPoints_mem_unipotent A i a') h
  exact ⟨Multiplicative.ofAdd.injective (D.rootPoints_injective _ hb),
    BialgHom.mapDomain_injective_of_surjective _ T.surjective ht,
    Multiplicative.ofAdd.injective (D.rootPoints_injective _ ha)⟩

end TauCeti.SplitMaximalTorus.RootGroups
