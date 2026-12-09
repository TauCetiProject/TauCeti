/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.Group
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Unramified.Finiteness

/-!
# Finiteness of Selmer groups of a number field

Let `K` be a number field, `G_K = Gal(K^alg / K)` and `M` a finite discrete `G_K`-module. For a
finite set `S` of finite places with local conditions `ℒ_v` at chosen places `A_v` above them, and
a finite set `P` of finite places, the Selmer group `H¹_{𝓛^P}(K, M)` of
`TauCeti.GaloisRep.selmerStructure` is finite
(`TauCeti.GaloisRep.finite_selmerGroup_selmerStructure`). Its classes are unramified at every
place above a finite place outside `S ∪ P`, and only finitely many classes are
(`TauCeti.RestrictedRamification.finite_setOf_explicitRes1_inertiaGroup_eq_zero`). No hypothesis
on `ℒ_v`, on the ramification of `M` or on complex conjugations is needed.

## Main results

* `Subgroup.explicitRes1_explicitRes1_eq_zero_iff`: restricting a class to `S` and then to a
  subgroup `T` of `S` gives zero exactly when restricting it to the image of `T` in `G` does.
* `TauCeti.GaloisRep.finite_selmerGroup_selmerStructure`: `H¹_{𝓛^P}(K, M)` is finite.

## Provenance

Ported from leanprover-community/riemann-hypothesis at bc0e48a9c6,
`src/Lib/ClassField/GreenbergWiles/SelmerLevels.lean` (`New.finite_cocycles_unramified_outside`
and its Selmer corollaries; Apache-2.0; descends from lsernau/grh-lean). Restated for Tau Ceti's
Selmer structures on continuous `H¹`, whose unramified conditions are taken at valuation subrings
of `K^alg`, and deduced from the finiteness statement at the primes of the algebraic integers.
-/

public section

open IsDedekindDomain NumberField TauCeti.ContCohomology

section Restriction

variable {G : Type*} [Group G] [TopologicalSpace G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- **Restriction in two steps detects vanishing on the image.** For a subgroup `S` of `G` and a
subgroup `T` of `S`, a class of `H¹(G, M)` restricts to zero on `T` through `S` exactly when it
restricts to zero on the image of `T` in `G`. -/
theorem Subgroup.explicitRes1_explicitRes1_eq_zero_iff (S : Subgroup G) (T : Subgroup S)
    (x : H1 G M) :
    explicitRes1 S M T (explicitRes1 G M S x) = 0 ↔ explicitRes1 G M (T.map S.subtype) x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    simp only [explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff, groupCohomology.IsCoboundary₁,
      cocyclesMap1_apply, AddMonoidHom.id_apply, TauCeti.ContinuousMonoidHom.subgroupSubtype_apply,
      Subgroup.mk_smul, Subtype.forall, Subgroup.mem_map, Subgroup.coe_subtype,
      forall_exists_index, and_imp]
    exact exists_congr fun m ↦ ⟨fun h a b hb hT hba ↦ by subst hba; exact h b hb hT,
      fun h a ha hT ↦ h a a ha hT rfl⟩

end Restriction

namespace TauCeti.GaloisRep

universe u

variable {K : Type u} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {M : Type u} [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) M]
  [ContinuousSMul (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) M]
  {A : ∀ v : S, {B : ValuationSubring (AlgebraicClosure K) // B.LiesOver v.val}}

/-- **Selmer groups of a number field are finite.** Let `K` be a number field, `M` a finite
discrete `Gal(K^alg / K)`-module, `S` a finite set of finite places of `K` with local conditions
`ℒ v` at places `A v` above them, and `P` a finite set of finite places. Then the Selmer group
`H¹_{𝓛^P}(K, M)` is finite. -/
theorem finite_selmerGroup_selmerStructure (hS : S.Finite)
    (ℒ : ∀ v : S, AddSubgroup (H1 ((A v).val.decompositionSubgroup K) M))
    {P : Set (HeightOneSpectrum (𝓞 K))} (hP : P.Finite) :
    ((selmerStructure M A ℒ P).selmerGroup :
      Set (H1 (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) M)).Finite := by
  -- `G_K` is by definition `Gal(K^alg / K)`; transfer the action to the type of the finiteness
  -- statement for classes unramified outside a finite set
  let _ : DistribMulAction (Field.absoluteGaloisGroup K) M :=
    ‹DistribMulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) M›
  have : ContinuousSMul (Field.absoluteGaloisGroup K) M :=
    ‹ContinuousSMul (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) M›
  refine (RestrictedRamification.finite_setOf_explicitRes1_inertiaGroup_eq_zero (S ∪ P)
    (hS.union hP) M).subset fun x hx v hv Q hQ hQv ↦ ?_
  have := hQ.isPrime
  -- `B = O_Q`, the valuation subring of `K^alg` at `Q`, lies over `v`, and `I_Q` is the image of
  -- `I_B ≤ D_B` in `G_K`; the Selmer condition at `B` is the vanishing on `I_B` through `D_B`
  let B := Q.valuationSubringAtPrime (AlgebraicClosure K)
  have hB : B.LiesOver v := by
    have h : B.IsCenteredAt (Q.under (𝓞 K)) := Ideal.isCenteredAt_valuationSubringAtPrime.under
    rwa [hQv] at h
  have h := (mem_selmerGroup_selmerStructure_iff.1 hx).2.1 v (fun h ↦ hv (.inl h))
    (fun h ↦ hv (.inr h)) B hB
  rw [inertiaGroup_eq_map_inertiaSubgroup]
  -- the goal is stated over `G_K` and `h` over `Gal(K^alg / K)`, the same group by definition
  exact (Subgroup.explicitRes1_explicitRes1_eq_zero_iff _ _ _).1 h

end TauCeti.GaloisRep
