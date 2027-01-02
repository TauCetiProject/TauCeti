/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace

/-!
# Dynamic subgroups of cocharacters of a split torus, compared through the roots

Let `T` be a split maximal torus of an affine group `G` with root groups `x_i` for a root datum, and
let `ψ` and `ψ'` be cocharacters of `T`. This file compares the dynamic subgroups `U(ψ)`, `P(ψ)` and
`P(ψ')` of `G` through the signs of the pairings `⟨α_i, ψ⟩` and `⟨α_i, ψ'⟩` with the roots.

The point `x_i(a)` lies in `U(ψ)` if and only if `⟨α_i, ψ⟩ > 0` or `a = 0`, and in `P(ψ)` if and
only if `⟨α_i, ψ⟩ ≥ 0` or `a = 0`, over every commutative algebra. Suppose that the cotangent space
of `G` is projective over the base, and let `K` be a field over the base with `G_K` smooth. Then the
Lie algebra of `G_K` gives two inclusions on points over every commutative `K`-algebra:
`P(ψ) ⊆ P(ψ')` if `⟨α_i, ψ'⟩ ≥ 0` whenever `⟨α_i, ψ⟩ ≥ 0`, and `U(ψ) ⊆ P(ψ')` if `⟨α_i, ψ'⟩ ≥ 0`
whenever `⟨α_i, ψ⟩ > 0`. The first inclusion needs `G_K` connected, because `P(ψ)` is the whole
group for `ψ = 1`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mem_unipotent_cocharacter_iff`: the root groups
  in `U(ψ)`.
* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mem_parabolic_cocharacter_iff`: the root groups
  in `P(ψ)`.
* `TauCeti.SplitMaximalTorus.RootGroups.parabolic_cocharacter_le_parabolic_cocharacter`: the
  inclusion `P(ψ) ⊆ P(ψ')` over algebras over a field.
* `TauCeti.SplitMaximalTorus.RootGroups.unipotent_cocharacter_le_parabolic_cocharacter`: the
  inclusion `U(ψ) ⊆ P(ψ')` over algebras over a field.

## References

* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open CategoryTheory TauCeti.Cocharacter
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} {r : ℕ} {ι : Type v} {Y : Type w}
  [AddCommGroup Y]

section RootPoints

variable [Algebra.FiniteType R H] {T : SplitMaximalTorus R H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)
  {A : Type*} [CommRing A] [Algebra R A]

/-- **The root groups in the dynamic unipotent subgroup of a cocharacter of the torus.** The point
`x_i(a)` lies in the dynamic unipotent subgroup of the cocharacter of `ψ` exactly when
`0 < ⟨α_i, ψ⟩` or `a = 0`. -/
@[simp]
theorem rootPoints_mem_unipotent_cocharacter_iff
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) (i : ι) (a : A) :
    D.rootPoints i (.ofAdd a) ∈ unipotent A (T.coordinateMap.hom.cocharacter ψ) ↔
      0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ∨ a = 0 := by
  rw [rootPoints_ofAdd]
  exact (D.hasConjugationWeight i).mapDomain_mem_unipotent_cocharacter_iff (D.rootHom_surjective i)
    ψ a

/-- **The root groups in a dynamic parabolic subgroup.** The point `x_i(a)` lies in `P(ψ)` exactly
when `0 ≤ ⟨α_i, ψ⟩` or `a = 0`. -/
@[simp]
theorem rootPoints_mem_parabolic_cocharacter_iff
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) (i : ι) (a : A) :
    D.rootPoints i (.ofAdd a) ∈ parabolic A (T.coordinateMap.hom.cocharacter ψ) ↔
      0 ≤ DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ∨ a = 0 := by
  rw [rootPoints_ofAdd]
  exact (D.hasConjugationWeight i).mapDomain_mem_parabolic_cocharacter_iff
    (D.rootHom_surjective i) ψ a

end RootPoints

section Field

variable [Algebra.FiniteType R H] [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)
  (K : Type u) [Field K] [Algebra R K]
  {A : Type*} [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]
  {ψ ψ' : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}

omit [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- A point of `G` lies in `P(ψ)` exactly when the corresponding point of `G_K` kills the ideal of
the dynamic parabolic subgroup of `ψ` in `G_K`. -/
private theorem mem_parabolic_cocharacter_iff_toIdeal_le_ker {g : WithConv (H →ₐ[R] A)} :
    g ∈ parabolic A (T.coordinateMap.hom.cocharacter ψ) ↔
      (parabolicDefiningHopfIdeal ((T.baseChange K).coordinateMap.hom.cocharacter ψ)).toIdeal ≤
        RingHom.ker (AlgHom.baseChangePointsMulEquiv (K := K) g).ofConv.toRingHom := by
  rw [← baseChangePointsMulEquiv_mem_parabolic_iff (S := K),
    ← BialgHom.cocharacter_monoidAlgebraBaseChange, ← hom_baseChange_coordinateMap,
    BialgHom.mem_parabolic_iff_toIdeal_le_ker]

omit [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- A point of `G` lies in `U(ψ)` exactly when the corresponding point of `G_K` kills the ideal of
the dynamic unipotent subgroup of `ψ` in `G_K`. -/
private theorem mem_unipotent_cocharacter_iff_toIdeal_le_ker {g : WithConv (H →ₐ[R] A)} :
    g ∈ unipotent A (T.coordinateMap.hom.cocharacter ψ) ↔
      ((T.baseChange K).coordinateMap.hom.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal ≤
        RingHom.ker (AlgHom.baseChangePointsMulEquiv (K := K) g).ofConv.toRingHom := by
  rw [← baseChangePointsMulEquiv_mem_unipotent_iff (S := K),
    ← BialgHom.cocharacter_monoidAlgebraBaseChange, ← hom_baseChange_coordinateMap,
    BialgHom.mem_unipotent_iff_toIdeal_le_ker]

include D

/-- **Inclusion of dynamic parabolic subgroups over a field.** If `⟨α_i, ψ'⟩ ≥ 0` for every root
`α_i` with `⟨α_i, ψ⟩ ≥ 0`, then the dynamic parabolic subgroup of `ψ` lies in that of `ψ'` on points
over every commutative algebra over a field `K` over `R` with `G_K` connected. Here `G` is of finite
type over `R` with projective cotangent space, so that `G_K` is smooth. -/
theorem parabolic_cocharacter_le_parabolic_cocharacter
    [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))]
    (h : ∀ i, 0 ≤ DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ →
      0 ≤ DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ') :
    parabolic A (T.coordinateMap.hom.cocharacter ψ) ≤
      parabolic A (T.coordinateMap.hom.cocharacter ψ') := by
  have := D.algebraSmooth_baseChange K
  intro g hg
  rw [mem_parabolic_cocharacter_iff_toIdeal_le_ker K] at hg ⊢
  refine (HopfIdeal.toIdeal_le_toIdeal.mpr ?_).trans hg
  refine (BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff (H := .of K (K ⊗[R] H))
    (T.baseChange K).coordinateMap.hom ψ ψ').mpr fun χ hχ ↦ ?_
  obtain ⟨i, rfl⟩ := D.nontrivialAdjointWeights_baseChange_subset_range_root K hχ
  exact h i

/-- **A dynamic unipotent subgroup inside a dynamic parabolic subgroup over a field.** If
`⟨α_i, ψ'⟩ ≥ 0` for every root `α_i` with `⟨α_i, ψ⟩ > 0`, then the dynamic unipotent subgroup of `ψ`
lies in the dynamic parabolic subgroup of `ψ'` on points over every commutative algebra over a field
`K` over `R` with `G_K` smooth, if `G` is of finite type with projective cotangent space. -/
theorem unipotent_cocharacter_le_parabolic_cocharacter [Algebra.Smooth K (K ⊗[R] H)]
    (h : ∀ i, 0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ →
      0 ≤ DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ') :
    unipotent A (T.coordinateMap.hom.cocharacter ψ) ≤
      parabolic A (T.coordinateMap.hom.cocharacter ψ') := by
  intro g hg
  rw [mem_unipotent_cocharacter_iff_toIdeal_le_ker K] at hg
  rw [mem_parabolic_cocharacter_iff_toIdeal_le_ker K]
  refine (HopfIdeal.toIdeal_le_toIdeal.mpr ?_).trans hg
  refine BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_unipotentDefiningHopfIdeal_cocharacter
    (H := .of K (K ⊗[R] H)) (T.baseChange K).coordinateMap.hom fun χ hχ ↦ ?_
  obtain ⟨i, rfl⟩ := D.nontrivialAdjointWeights_baseChange_subset_range_root K hχ
  exact h i

end Field

end TauCeti.SplitMaximalTorus.RootGroups
