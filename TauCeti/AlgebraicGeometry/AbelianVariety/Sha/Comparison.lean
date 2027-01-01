/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Sha.Classical
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Topology.Algebra.Valued.NormedValued
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Approximation
import TauCeti.Analysis.Normed.Field.WithAbs
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic

/-!
# The two descriptions of the Tate–Shafarevich group agree

Let `A` be an abelian variety over a number field `K`. The group `A.sha` consists of the classes in
`H¹(K, A)` that are trivial in `H¹(K_v, A(Kˢ))` for every place `v`, and `A.classicalSha` of those
that are trivial in `H¹(K_v, A(K_vˢ))` for every `v`. This file shows that they are the same group.
At each place the map `H¹(K_v, A(Kˢ)) → H¹(K_v, A(K_vˢ))` is an isomorphism, by
`AbelianVariety.resPointRepH1Map_bijective`, which applies because `K_v` is a complete field in
which `K` is dense, whether `v` is finite or infinite.

## Main definitions

* `AbelianVariety.shaEquivClassicalSha`: the isomorphism `A.sha ≃+ A.classicalSha`.

## Main results

* `AbelianVariety.resPointRepH1Map_completion_bijective`: the map
  `H¹(K_v, A(Kˢ)) → H¹(K_v, A(K_vˢ))` is bijective, for every place `v`.
* `AbelianVariety.pointRes_completion_eq_zero_iff`: triviality in `H¹(K_v, A(K_vˢ))` is triviality
  in `H¹(K_v, A(Kˢ))`, for every place `v`.
* `AbelianVariety.pointRepH1Equiv_mem_sha_iff` and
  `AbelianVariety.map_pointRepH1Equiv_classicalSha`: the two groups correspond under
  `AbelianVariety.pointRepH1Equiv`.
* `AbelianVariety.shaToClassicalSha_bijective`: the inclusion of `A.sha` in `A.classicalSha` is
  bijective.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3, Remark 3.10, and §6.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open TauCeti.ContCohomology TauCeti.GlobalNumberFields

universe u

variable {K : Type u} [Field K] [NumberField K] {A B : AbelianVariety K}

variable (A) in
/-- **The local cohomology of `A` can be computed with the coefficients `A(Kˢ)`.** For every place
`v` of a number field `K`, finite or infinite, the map `H¹(K_v, A(Kˢ)) → H¹(K_v, A(K_vˢ))` is
bijective. -/
theorem resPointRepH1Map_completion_bijective :
    ∀ v : Place K, Function.Bijective (A.resPointRepH1Map v.Completion)
  | .inl v => by
    -- Give `K_v` the norm of its discrete valuation.
    let _ := Valuation.IsRankOneDiscrete.rankOne
      (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))) one_lt_two
    let _ : NontriviallyNormedField (v.adicCompletion K) := Valued.toNontriviallyNormedField _ _
    exact A.resPointRepH1Map_bijective (M := v.adicCompletion K) (v.denseRange_algebraMap K)
  | .inr w =>
    A.resPointRepH1Map_bijective (M := w.Completion)
      (AbsoluteValue.Completion.denseRange_algebraMap w.val)

/-- **Triviality at a place does not depend on the coefficients.** For every place `v` of a number
field `K`, finite or infinite, a class of `H¹(K, A)` is trivial in `H¹(K_v, A(K_vˢ))` exactly when
it is trivial in `H¹(K_v, A(Kˢ))`. -/
theorem pointRes_completion_eq_zero_iff (v : Place K)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure v.Completion)
    {x : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)} :
    A.pointRes τ x = 0 ↔
      (ContinuousCohomology.resMap (Field.absoluteGaloisGroup.map (algebraMap K v.Completion))
        (𝟙 (A.pointRep.res _)) 1).hom (A.pointRepH1Equiv x) = 0 := by
  rw [← resPointRepH1Map_resMap, map_eq_zero_iff _ (A.resPointRepH1Map_completion_bijective v).1]

/-- **The two Tate–Shafarevich groups agree**: a class of `H¹(K, A)` is trivial in `H¹(K_v, A(Kˢ))`
for every place `v` exactly when it is trivial in `H¹(K_v, A(K_vˢ))` for every `v`. -/
theorem pointRepH1Equiv_mem_sha_iff {x : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)} :
    A.pointRepH1Equiv x ∈ A.sha ↔ x ∈ A.classicalSha := by
  rw [mem_sha_iff, mem_classicalSha_iff fun _ ↦ IsSepClosed.lift]
  exact forall_congr' fun v ↦ (pointRes_completion_eq_zero_iff v _).symm

variable (A) in
/-- **`Sha(A/K)` is the classical Tate–Shafarevich group**, under the identification
`AbelianVariety.pointRepH1Equiv` of the two descriptions of `H¹(K, A)`. -/
theorem map_pointRepH1Equiv_classicalSha :
    A.classicalSha.map A.pointRepH1Equiv.toAddMonoidHom = A.sha := by
  ext y
  obtain ⟨x, rfl⟩ := A.pointRepH1Equiv.surjective y
  rw [pointRepH1Equiv_mem_sha_iff]
  exact AddSubgroup.mem_map_iff_mem A.pointRepH1Equiv.injective

variable (A) in
/-- **The inclusion of `Sha(A/K)` in the classical Tate–Shafarevich group is bijective.** -/
theorem shaToClassicalSha_bijective : Function.Bijective A.shaToClassicalSha :=
  ⟨A.shaToClassicalSha_injective, fun x ↦
    ⟨⟨A.pointRepH1Equiv x, pointRepH1Equiv_mem_sha_iff.2 x.property⟩, Subtype.ext <| by
      rw [coe_shaToClassicalSha]
      exact A.pointRepH1Equiv.symm_apply_apply _⟩⟩

variable (A) in
/-- **The isomorphism of `Sha(A/K)`**, defined with the coefficients `A(Kˢ)` at every place, **with
the classical Tate–Shafarevich group**, defined with the coefficients `A(K_vˢ)`. It is natural in
`A` by `AbelianVariety.shaToClassicalSha_shaMap`. -/
def shaEquivClassicalSha : A.sha ≃+ A.classicalSha :=
  AddEquiv.ofBijective A.shaToClassicalSha A.shaToClassicalSha_bijective

/-- The isomorphism `A.shaEquivClassicalSha` is the inclusion `A.shaToClassicalSha`. -/
@[simp]
theorem shaEquivClassicalSha_apply (x : A.sha) :
    A.shaEquivClassicalSha x = A.shaToClassicalSha x :=
  (rfl)

/-- The inverse of `A.shaEquivClassicalSha` is the comparison `AbelianVariety.pointRepH1Equiv` of
the two descriptions of `H¹(K, A)`. -/
@[simp]
theorem coe_shaEquivClassicalSha_symm (x : A.classicalSha) :
    (A.shaEquivClassicalSha.symm x : continuousCohomology 1 A.pointRep) =
      A.pointRepH1Equiv (x : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)) := by
  obtain ⟨y, rfl⟩ := A.shaEquivClassicalSha.surjective x
  rw [AddEquiv.symm_apply_apply, shaEquivClassicalSha_apply, coe_shaToClassicalSha,
    AddEquiv.apply_symm_apply]

end TauCeti.AlgebraicGeometry.AbelianVariety
