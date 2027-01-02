/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Fiberwise
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.RingTheory.Ideal.Quotient.Ker.Equiv
import TauCeti.RingTheory.Idempotents.Connected.Geometric
import TauCeti.RingTheory.LocalRing.Card

/-!
# Centralizers of regular cocharacters in a group with root groups

Let `G` be an affine group of finite type over a commutative ring `R` with projective cotangent
space, with a split maximal torus `T` and a system of root groups. A cocharacter of `T` is *regular*
if it pairs to a nonzero integer with every root. This file shows that the centralizer of a regular
cocharacter is `T`, in every connected fibre of `G` and, if the geometric fibres of `G` are
connected, over `R`.

Let `k` be a field over `R` such that `G_k` is connected. The fibre `G_k` is smooth
(`TauCeti.SplitMaximalTorus.RootGroups.algebraSmooth_baseChange`), so the centralizer can be
compared with `T_k` on Lie algebras. There the weights of `T_k` are `1`, with weight space
`Lie T_k`, and roots
(`TauCeti.SplitMaximalTorus.RootGroups.nontrivialAdjointWeights_baseChange_subset_range_root`).
Over `R` the torus `T` is a flat closed subgroup of the centralizer, and the two have the same
fibres. The group is not assumed to be flat or reductive.

On points, the centralizer of a regular cocharacter in `G(A)` is `T(A)` for every commutative
`k`-algebra `A`. If `k` is infinite, then a regular cocharacter exists and is determined by its
values at the points of `𝔾ₘ`, so `T(k)` is its own centralizer in `G(k)`.

If `G` is itself a connected group of finite type over a field, then it is smooth, and `T` is the
centralizer in `G` of its regular cocharacters. There is no condition on the characteristic.

## Main results

In the namespace `TauCeti.SplitMaximalTorus.RootGroups`:

* `leviDefiningHopfIdeal_cocharacter_baseChange_eq_definingIdeal`: in a connected fibre `G_k` the
  torus is the centralizer of its regular cocharacters.
* `leviDefiningHopfIdeal_cocharacter_eq_definingIdeal_of_forall_connectedSpace`: if the
  geometric fibres of `G` are connected, then `T` is the centralizer of its regular cocharacters
  over `R`.
* `levi_cocharacter_eq_range_of_forall_pairing_ne_zero`: if `G_k` is connected, then the
  centralizer of a regular cocharacter in `G(A)` is `T(A)`, for every commutative `k`-algebra `A`.
* `mem_range_mapDomain_of_forall_commute`: if `G_k` is connected and `k` is infinite, then `T(k)`
  is its own centralizer in `G(k)`.
* `leviDefiningHopfIdeal_cocharacter_eq_definingIdeal`: if `G` is a connected group of finite type
  over a field, then `T` is the centralizer in `G` of its regular cocharacters.

## References

* J. S. Milne, *Algebraic Groups* (2017), §13.d and §21.d.
* B. Conrad, *Reductive group schemes*, Theorem 4.1.7 and §5.1.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §4.1.
-/

public section

open TauCeti.HopfIdeal
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

section BaseChange

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] {r : ℕ} {T : SplitMaximalTorus R H r}
  {ι Y : Type*} [AddCommGroup Y] {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)
  (k : Type u) [Field k] [Algebra R k] [ConnectedSpace (PrimeSpectrum (k ⊗[R] H))]

include D

/-- **The torus is the centralizer of its regular cocharacters** in every connected fibre of a group
with root groups. Let `G` be of finite type over `R` with projective cotangent space, `k` a field
over `R` with `G_k` connected, and `ψ` a cocharacter of `T` with `⟨α, ψ⟩ ≠ 0` for every root `α`.
Then the centralizer of `ψ` in `G_k` is `T_k`. The characteristic of `k` is arbitrary. -/
theorem leviDefiningHopfIdeal_cocharacter_baseChange_eq_definingIdeal
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ i, DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ≠ 0) :
    Cocharacter.leviDefiningHopfIdeal ((T.baseChange k).coordinateMap.hom.cocharacter ψ) =
      (T.baseChange k).definingIdeal := by
  have := D.algebraSmooth_baseChange k
  have : Algebra.Smooth k (k ⊗[R] H ⧸
      (HopfIdeal.kerOfSurjective _ (T.baseChange k).surjective).toIdeal) := by
    rw [← (T.baseChange k).definingIdeal_eq_kerOfSurjective]
    exact (smoothCommHopfAlgProperty_iff _).mp
      ((T.baseChange k).splitTorus_quotient.torus k _).smooth
  rw [(T.baseChange k).definingIdeal_eq_kerOfSurjective]
  refine BialgHom.leviDefiningHopfIdeal_cocharacter_eq_kerOfSurjective (T.baseChange k).surjective
    (fun x hx ↦ ?_) fun χ hχ ↦ ?_
  · -- `Lie T_k` is the scalar extension of `Lie T`, the weight space of weight `1`.
    suffices h : Derivation.adjointWeightSpace (T.baseChange k).coordinateMap.hom 1 ≤
        ((T.baseChange k).definingIdeal.lieSubalgebra (B := k)).toSubmodule.comap
          (Derivation.cotangentLinearEquiv (R := k) (A := k ⊗[R] H) (B := k)).toLinearMap by
      rw [← (T.baseChange k).definingIdeal_eq_kerOfSurjective]
      exact h hx
    rw [SplitMaximalTorus.adjointWeightSpace_baseChange, Submodule.map_le_iff_le_comap,
      Submodule.baseChange_le_iff_le_comap, D.adjointWeightSpace_one, definingIdeal_baseChange]
    rintro _ ⟨y, rfl⟩
    refine CommHopfAlgCat.cotangentDualBaseChangeEquiv_tmul_mem_lieSubalgebra_baseChangeHopfIdeal
      ?_ 1
    rw [Derivation.cotangentLinearEquiv_dualCotangentMap, T.definingIdeal_eq_kerOfSurjective,
      BialgHom.lieSubalgebra_kerOfSurjective]
    exact ⟨_, derivationCompLieHom_apply _ _⟩
  · obtain ⟨i, rfl⟩ := D.nontrivialAdjointWeights_baseChange_subset_range_root k hχ
    exact hψ i

/-- **The centralizer of a regular cocharacter is the torus**, over every commutative ring `R`. Let
`G` be of finite type over `R` with projective cotangent space and connected geometric fibres, with
root groups for a split maximal torus `T`. The centralizer of a cocharacter of `T` that pairs to a
nonzero integer with every root is `T`. -/
theorem leviDefiningHopfIdeal_cocharacter_eq_definingIdeal_of_forall_connectedSpace
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hconn : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
      ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))
    (hψ : ∀ i, DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ≠ 0) :
    Cocharacter.leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) = T.definingIdeal := by
  let X := DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup (ULift.{u} (Fin r)))
  have : Algebra.Smooth R X := SplitTorus.algebraSmooth_coordinateRing R _
  let e : (H ⧸ T.definingIdeal.toIdeal) ≃ₐ[R] X :=
    Ideal.quotientAlgEquivOfKerEq (f := T.coordinateMap.hom.toAlgHom)
      (by simpa using T.surjective) (by
      rw [T.definingIdeal_eq_kerOfSurjective, HopfIdeal.kerOfSurjective_toIdeal])
  have : Algebra.Smooth R (H ⧸ T.definingIdeal.toIdeal) := .of_equiv e.symm
  refine HopfIdeal.eq_of_le_of_forall_residueField
    (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ) fun p ↦ ?_
  -- The fibre of `G` at `p` is connected, because its geometric fibre is.
  have := hconn (AlgebraicClosure p.asIdeal.ResidueField)
  have : ConnectedSpace (PrimeSpectrum (p.asIdeal.ResidueField ⊗[R] H)) :=
    connectedSpace_primeSpectrum_tensorProduct_of_tower R _
      (AlgebraicClosure p.asIdeal.ResidueField) H
  have key := D.leviDefiningHopfIdeal_cocharacter_baseChange_eq_definingIdeal
    p.asIdeal.ResidueField hψ
  rw [definingIdeal_baseChange, hom_baseChange_coordinateMap,
    BialgHom.cocharacter_monoidAlgebraBaseChange] at key
  exact (Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal _).trans key

/-- **The centralizer of a regular cocharacter on points.** Let `G` be of finite type over `R` with
projective cotangent space, `k` a field over `R` with `G_k` connected, and `ψ` a cocharacter of `T`
with `⟨α, ψ⟩ ≠ 0` for every root `α`. Then the centralizer of `ψ` in `G(A)` is `T(A)`, for every
commutative `k`-algebra `A`. -/
theorem levi_cocharacter_eq_range_of_forall_pairing_ne_zero
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ i, DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ≠ 0)
    {A : Type*} [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower R k A] :
    Cocharacter.levi A (T.coordinateMap.hom.cocharacter ψ) =
      (T.coordinateMap.hom.mapDomain (A := A)).range := by
  have hk : Cocharacter.levi A ((T.baseChange k).coordinateMap.hom.cocharacter ψ) =
      CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.baseChange (K := k) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := k) T.definingIdeal) (CommAlgCat.of k A) := by
    rw [← definingIdeal_baseChange,
      ← D.leviDefiningHopfIdeal_cocharacter_baseChange_eq_definingIdeal k hψ]
    exact (Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal _ (CommAlgCat.of k A)).symm
  have hT := quotientPointsSubgroup_kerOfSurjective_eq_range T.coordinateMap.hom T.surjective
    (CommAlgCat.of R A)
  rw [← T.definingIdeal_eq_kerOfSurjective] at hT
  ext g
  rw [← Cocharacter.baseChangePointsMulEquiv_mem_levi_iff (S := k),
    ← BialgHom.cocharacter_monoidAlgebraBaseChange, ← hom_baseChange_coordinateMap, hk]
  exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem (K := k)
    T.definingIdeal g).symm.trans (SetLike.ext_iff.mp hT g)

variable {k}

/-- **The torus is its own centralizer on points.** Let `G` be of finite type over `R` with
projective cotangent space, and let `k` be an infinite field over `R` with `G_k` connected. Then a
point of `G` over `k` which commutes with the points of `T` over `k` is a point of `T`. -/
theorem mem_range_mapDomain_of_forall_commute [Infinite k] {g : WithConv (H →ₐ[R] k)}
    (hg : ∀ t, Commute (T.coordinateMap.hom.mapDomain t) g) :
    g ∈ (T.coordinateMap.hom.mapDomain (A := k)).range := by
  have := (algebraMap R k).domain_nontrivial
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  -- No root kills the cocharacter `ψ`.
  obtain ⟨ψ, hψ⟩ := SplitTorus.exists_forall_pairing_ne_zero
    (Set.finite_range fun i ↦ Multiplicative.ofAdd (P.root i))
      (by rintro ⟨i, hi⟩; exact P.ne_zero i (ofAdd_eq_one.mp hi))
  rw [← D.levi_cocharacter_eq_range_of_forall_pairing_ne_zero k fun i ↦ hψ _ ⟨i, rfl⟩]
  refine BialgHom.mem_levi_of_infinite_commute_pointsHom _ ?_
  have hc (c : kˣ) :
      Commute g (Cocharacter.pointsHom k (T.coordinateMap.hom.cocharacter ψ) c) := by
    rw [BialgHom.pointsHom_cocharacter]
    exact (hg _).symm
  simpa only [hc, Set.ofPred_true] using Set.infinite_univ (α := kˣ)

end BaseChange

section Field

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y]
  {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)
  {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}

include D

/-- **The centralizer of a regular cocharacter is the torus.** Let `G` be connected of finite type
over a field, with a system of root groups for the split maximal torus `T`. If the cocharacter `ψ`
of `T` pairs to a nonzero integer with every root, then its centralizer in `G` is `T`. -/
theorem leviDefiningHopfIdeal_cocharacter_eq_definingIdeal
    (hψ : ∀ i, DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ≠ 0) :
    Cocharacter.leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) = T.definingIdeal := by
  have := D.algebraSmooth
  refine T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal_of_forall_mem
    (fun _ ↦ D.mem_adjointWeightSpace_one_iff.mp) fun χ hχ ↦ ?_
  obtain ⟨i, rfl⟩ := D.nontrivialAdjointWeights_subset_range_root hχ
  exact hψ i

end Field

end TauCeti.SplitMaximalTorus.RootGroups
