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
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.OpenCell.Unipotent
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.RingTheory.Idempotents.Connected.Geometric
import TauCeti.RingTheory.Spectrum.Prime.Point

/-!
# Dynamic subgroups of cocharacters of a split torus, compared through the roots

Let `T` be a split maximal torus of an affine group `G` with root groups `x_i` for a root datum, and
let `ψ` and `ψ'` be cocharacters of `T`. This file compares the dynamic subgroups `U(ψ)`, `P(ψ)` and
`P(ψ')` of `G` through the signs of the pairings `⟨α_i, ψ⟩` and `⟨α_i, ψ'⟩` with the roots.

The point `x_i(a)` lies in `U(ψ)` if and only if `⟨α_i, ψ⟩ > 0` or `a = 0`, and in `P(ψ)` if and
only if `⟨α_i, ψ⟩ ≥ 0` or `a = 0`, over every commutative algebra. Suppose that the cotangent space
of `G` is projective over the base. Then the points of `U(ψ)` are products of points of root groups,
so `U(ψ) ⊆ P(ψ')` if `⟨α_i, ψ'⟩ ≥ 0` whenever `⟨α_i, ψ⟩ > 0`, again over every commutative algebra.
If `K` is a field over the base with `G_K` connected, then the Lie algebra of `G_K` gives
`P(ψ) ⊆ P(ψ')` on points over every commutative `K`-algebra if `⟨α_i, ψ'⟩ ≥ 0` whenever
`⟨α_i, ψ⟩ ≥ 0`. Here connectedness is needed, because `P(ψ)` is the whole group for `ψ = 1`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mem_unipotent_cocharacter_iff`: the root groups
  in `U(ψ)`.
* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mem_parabolic_cocharacter_iff`: the root groups
  in `P(ψ)`.
* `TauCeti.SplitMaximalTorus.RootGroups.unipotent_cocharacter_le_parabolic_cocharacter`: the
  inclusion `U(ψ) ⊆ P(ψ')`.
* `TauCeti.SplitMaximalTorus.RootGroups.parabolic_cocharacter_le_parabolic_cocharacter`: the
  inclusion `P(ψ) ⊆ P(ψ')` over algebras over a field.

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
  exact (D.hasConjugationWeight i).mapDomain_mem_unipotent_cocharacter_iff
    (BialgHom.mapDomain_injective_of_surjective _ (D.rootHom_surjective i)) ψ a

/-- **The root groups in a dynamic parabolic subgroup.** The point `x_i(a)` lies in `P(ψ)` exactly
when `0 ≤ ⟨α_i, ψ⟩` or `a = 0`. -/
@[simp]
theorem rootPoints_mem_parabolic_cocharacter_iff
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) (i : ι) (a : A) :
    D.rootPoints i (.ofAdd a) ∈ parabolic A (T.coordinateMap.hom.cocharacter ψ) ↔
      0 ≤ DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ∨ a = 0 := by
  rw [rootPoints_ofAdd]
  exact (D.hasConjugationWeight i).mapDomain_mem_parabolic_cocharacter_iff
    (BialgHom.mapDomain_injective_of_surjective _ (D.rootHom_surjective i)) ψ a

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {ψ ψ' : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}

include D in
/-- **A dynamic unipotent subgroup inside a dynamic parabolic subgroup.** If `⟨α_i, ψ'⟩ ≥ 0` for
every root `α_i` with `⟨α_i, ψ⟩ > 0`, then the dynamic unipotent subgroup of `ψ` lies in the dynamic
parabolic subgroup of `ψ'` on points over every commutative algebra, if `G` is of finite type with
projective cotangent space. -/
theorem unipotent_cocharacter_le_parabolic_cocharacter
    (h : ∀ i, 0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ →
      0 ≤ DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ') :
    unipotent A (T.coordinateMap.hom.cocharacter ψ) ≤
      parabolic A (T.coordinateMap.hom.cocharacter ψ') := by
  intro g hg
  obtain hR | hR := subsingleton_or_nontrivial R
  · have := Module.subsingleton R A
    have h1 : g = 1 := WithConv.ofConv_injective (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)
    exact h1 ▸ one_mem _
  have := D.finite_index
  -- The point `g` is a product of points of the root groups with `⟨α_i, ψ⟩ > 0`.
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin
    {i // 0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ}
  have he : Set.BijOn (fun k ↦ (e.symm k : ι)) .univ
      {i | 0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ} :=
    ⟨fun k _ ↦ (e.symm k).property, (Subtype.val_injective.comp e.symm.injective).injOn,
      fun i hi ↦ ⟨e ⟨i, hi⟩, Set.mem_univ _, by simp⟩⟩
  obtain ⟨a, rfl⟩ := (D.mem_unipotent_iff_exists_rootProd he).mp hg
  rw [rootProd_def]
  refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
  exact (D.rootPoints_mem_parabolic_cocharacter_iff ψ' _ _).mpr (.inl (h _ (e.symm k).property))

end RootPoints

section Field

variable [Algebra.FiniteType R H] [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)
  {ψ ψ' : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}

omit [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- A point of `G` lies in `P(ψ)` exactly when the corresponding point of `G_K` kills the ideal of
the dynamic parabolic subgroup of `ψ` in `G_K`. -/
private theorem mem_parabolic_cocharacter_iff_toIdeal_le_ker (K : Type u) [CommRing K] [Algebra R K]
    {A : Type*} [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]
    {g : WithConv (H →ₐ[R] A)} :
    g ∈ parabolic A (T.coordinateMap.hom.cocharacter ψ) ↔
      (parabolicDefiningHopfIdeal ((T.baseChange K).coordinateMap.hom.cocharacter ψ)).toIdeal ≤
        RingHom.ker (AlgHom.baseChangePointsMulEquiv (K := K) g).ofConv.toRingHom := by
  rw [← baseChangePointsMulEquiv_mem_parabolic_iff (S := K),
    ← BialgHom.cocharacter_monoidAlgebraBaseChange, ← hom_baseChange_coordinateMap,
    BialgHom.mem_parabolic_iff_toIdeal_le_ker]

include D in
/-- **Inclusion of dynamic parabolic subgroups over a field.** If `⟨α_i, ψ'⟩ ≥ 0` for every root
`α_i` with `⟨α_i, ψ⟩ ≥ 0`, then the dynamic parabolic subgroup of `ψ` lies in that of `ψ'` on points
over every commutative algebra over a field `K` over `R`, in any universe, with `G_K` connected.
Here `G` is of finite type over `R` with projective cotangent space, so that `G_K` is smooth. -/
theorem parabolic_cocharacter_le_parabolic_cocharacter (K : Type*) [Field K] [Algebra R K]
    {A : Type*} [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]
    [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))]
    (h : ∀ i, 0 ≤ DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ →
      0 ≤ DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ') :
    parabolic A (T.coordinateMap.hom.cocharacter ψ) ≤
      parabolic A (T.coordinateMap.hom.cocharacter ψ') := by
  -- Replace `K` by the residue field `k` of its point of `Spec R`, in the universe of `R`.
  let p := RingHom.ker (algebraMap R K)
  have : p.IsPrime := RingHom.ker_isPrime _
  let k := p.ResidueField
  obtain ⟨_, _⟩ := Ideal.exists_algebra_residueField_isScalarTower (F := K) p rfl
  have := (IsScalarTower.toAlgHom R k K).connectedSpace_primeSpectrum_tensorProduct (A := H)
  let _ : Algebra k A := ((algebraMap K A).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower R k A := .of_algHom
    ((IsScalarTower.toAlgHom R K A).comp (IsScalarTower.toAlgHom R k K))
  have := D.algebraSmooth_baseChange k
  intro g hg
  rw [mem_parabolic_cocharacter_iff_toIdeal_le_ker k] at hg ⊢
  refine (HopfIdeal.toIdeal_le_toIdeal.mpr ?_).trans hg
  refine (BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff (H := .of k (k ⊗[R] H))
    (T.baseChange k).coordinateMap.hom ψ ψ').mpr fun χ hχ ↦ ?_
  obtain ⟨i, rfl⟩ := D.nontrivialAdjointWeights_baseChange_subset_range_root k hχ
  exact h i

end Field

end TauCeti.SplitMaximalTorus.RootGroups
